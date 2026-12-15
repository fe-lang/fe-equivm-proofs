# From a Fe program to its bytes

What the end-to-end theorems say, how they are checked, what they rest on and what they leave out. The files are in this
directory (`Fe/Sonatina/Link2`) unless named otherwise.

## The claim

For one contract, as one run of the compiler built it: every call, and every deployment, runs out of gas or of stack, or
ends as the Fe program means. The Lean kernel checks it for each compile. It is not a proof that the compiler is correct.

- **What the program means** is fe-spec's interpreter on the compiler's normalized program `P` (`feModel`, `Statement.lean`),
  with the EVM itself making the calls to other contracts.
- **"Ends as"** (profile `P1`, `Fe/EVM/Refine.lean`) compares success or revert, the returned bytes, the revert data, the
  accounts with their storage and balances, and the logs. It does not compare gas, refunds or the self-destruct set.

| Theorem of an instance | Says |
| --- | --- |
| `runtime_refines_fe`, `deploy_refines_fe` | a call, or a deployment, runs out of gas or of stack or ends as `P` means |
| `deployed_refines_fe` (`Deployed.lean`) | both in one: the code a successful deployment returns, the constructor's effects, and every later call of that code, against one model |
| `runtime_ends_fe`, `deploy_ends_fe` (`../Term/`) | the same without the excuse, from a stated amount of gas on |
| `program_ok`, `selectors_ok`, `spec_check` (`ProgramOk.lean`) | `P` itself is well formed: see below |

`deployed_refines_fe` has a companion, `created_refines_fe`: the same at a creation by an account that exists.

`O1v/FeConstant` and `O1v/FeCodeScalar` are complete instances in the build; `scripts/GenInstance.lean e2e` writes them, and
larger ones are generated and checked outside the default build. Each landing that touches the proofs checks the four contracts of
`scripts/land/e2e.json` again. `scripts/expected/e2e.tsv` records a wider run, of 68 contracts chosen because link 2 was known or
hoped to take them, at `-O1 --verified`: 57 have every theorem above but the two `ends`, and 55 of them have those too. The
other 11 are refused, with the reason in the table. It is the record of one run at the commit it names, not checked at each change.

## The links

| From | To | Where |
| --- | --- | --- |
| Fe source | the normalized program `P` | trusted |
| `P` | the unoptimized Sonatina IR | this directory: `checkFull` and its soundness theorems |
| unoptimized IR | optimized IR | `../Stage3/Steps/ModOpt*.lean`, a checker for each kind of pass step |
| optimized IR | lowered machine IR | `../Stage3/` |
| lowered machine IR | final machine IR | `../Steps/` |
| final machine IR | bytes | `../Check*.lean` |

Each checker reads the compiler's record of a step and answers yes or no. Its soundness theorem is proved once: if it says
yes, the later program does what the earlier one does. A record is never trusted; a wrong one can only be refused.

## What the theorems rest on

- Lean's kernel with `propext`, `Classical.choice` and `Quot.sound`. No `native_decide`, and no axiom of our own.
- EVMLean, the EVM's semantics.
- fe-spec, the meaning of `P`, and the compiler's front end up to `P`.
- The JSON reader. `InputCheck.lean` of an instance compares its constants with the compiler's files; that the reader reads
  a file rightly is not a theorem.

`P` records the storage layout and the entry plan, so an error there would be in the model and in the bytes alike. `programOk P`
rules out the plain ones: fields and their parts do not overlap, stored values read back, selectors differ, and there is at
most one fallback. Entries of mappings and dynamic arrays lie apart only if Keccak-256 does not collide, which is an explicit
premise, and offsets that library code packs itself (`LaneCodec`) are not checked. The end theorems do not mention `programOk`; it stands
beside them.

## What they leave out

- **Running out of gas or of stack is excused** by the `refines` theorems. Code that always ran out would satisfy them.
  `Term.check` closes this where it accepts the bytes: it computes a gas amount from which no run is cut short. It refuses
  most external calls, loops without a constant trip count and memory of unbounded size. The amount leaves out the
  transaction's own cost and the 200 gas for each deployed byte.
- **Calldata** must be shorter than 2^64 bytes, and so must creation code with its arguments.
- **The chain id** is the one EVMLean fixes, 1. Nothing is said of a contract that reads it on another chain.
- **Creation code of other contracts**: the model is given none (`creations := []`), so a contract that creates others is not covered.
- **Immutable fields**: one `u256` that `init` sets to a constructor argument. Others are refused.
- **The compiler's settings**: the generated instances are for `-O1 --verified`, which leaves out passes that have no checker.

A contract outside these limits is refused, with a reason. It never gets a weaker theorem.
