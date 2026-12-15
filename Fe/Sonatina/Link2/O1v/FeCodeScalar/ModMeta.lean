import Fe.Sonatina.Stage3.Steps.SelectCheck
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModDecls
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_0
import Fe.Sonatina.Link2.O1v.FeCodeScalar.ModFns_1

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

noncomputable def mmod_0 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_1], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_1 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_2], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_2 : HModule := { structs := mStructs, funcs := [mfn_0, mfn_5], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_3 : HModule := { structs := mStructs, funcs := [mfn_3, mfn_5], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_4 : HModule := { structs := mStructs, funcs := [mfn_3, mfn_6], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_5 : HModule := { structs := mStructs, funcs := [mfn_3, mfn_6, mfn_8, mfn_14, mfn_10, mfn_11, mfn_12, mfn_13], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_6 : HModule := { structs := mStructs, funcs := [mfn_3, mfn_7, mfn_8, mfn_9, mfn_10, mfn_11, mfn_12, mfn_13], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_7 : HModule := { structs := mStructs, funcs := [mfn_3, mfn_7, mfn_8, mfn_9, mfn_10, mfn_15, mfn_12, mfn_13], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_8 : HModule := { structs := mStructs, funcs := [mfn_3, mfn_7, mfn_8, mfn_16, mfn_10, mfn_17, mfn_12, mfn_13], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_9 : HModule := { structs := mStructs, funcs := [mfn_18, mfn_7, mfn_8, mfn_19, mfn_10, mfn_20, mfn_12, mfn_13], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_10 : HModule := { structs := mStructs, funcs := [mfn_21, mfn_7, mfn_22, mfn_23, mfn_10, mfn_24, mfn_12, mfn_13], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_11 : HModule := { structs := mStructs, funcs := [mfn_25, mfn_7, mfn_26, mfn_27, mfn_10, mfn_28, mfn_12, mfn_13], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_12 : HModule := { structs := mStructs, funcs := [mfn_25, mfn_7, mfn_26, mfn_29, mfn_10, mfn_30, mfn_12, mfn_13], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_13 : HModule := { structs := mStructs, funcs := [mfn_32, mfn_7, mfn_26, mfn_34, mfn_10, mfn_30, mfn_12, mfn_13], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_14 : HModule := { structs := mStructs, funcs := [mfn_32, mfn_7, mfn_26, mfn_38, mfn_39, mfn_30, mfn_12, mfn_13], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_15 : HModule := { structs := mStructs, funcs := [mfn_35, mfn_7, mfn_26, mfn_38, mfn_39, mfn_30, mfn_12, mfn_13], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_16 : HModule := { structs := mStructs, funcs := [mfn_42, mfn_7, mfn_26, mfn_45, mfn_39, mfn_48, mfn_12, mfn_13], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_17 : HModule := { structs := mStructs, funcs := [mfn_49, mfn_7, mfn_26, mfn_50, mfn_39, mfn_48, mfn_51, mfn_13], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_18 : HModule := { structs := mStructs, funcs := [mfn_52, mfn_53, mfn_54, mfn_56, mfn_57, mfn_58, mfn_59, mfn_60], fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_19 : HModule := { structs := mStructs, funcs := ([mfn_52, mfn_53, mfn_54, mfn_56, mfn_57, mfn_58, mfn_59, mfn_60, mfn_68, mfn_69, mfn_134, mfn_135, mfn_144, mfn_137, mfn_74, mfn_138, mfn_139, mfn_140, mfn_78, mfn_147, mfn_155, mfn_156, mfn_82, mfn_157, mfn_84, mfn_148, mfn_158, mfn_149, mfn_159, mfn_150, mfn_126, mfn_141] ++ ([mfn_127, mfn_142, mfn_143, mfn_95, mfn_96, mfn_97, mfn_98, mfn_99, mfn_151, mfn_152, mfn_102, mfn_103, mfn_104, mfn_128, mfn_106, mfn_107, mfn_108, mfn_109, mfn_110, mfn_129, mfn_112, mfn_153, mfn_114, mfn_115, mfn_130, mfn_131, mfn_132, mfn_133, mfn_120, mfn_154, mfn_122, mfn_123] ++ [mfn_124])), fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_20 : HModule := { structs := mStructs, funcs := ([mfn_61, mfn_53, mfn_62, mfn_63, mfn_64, mfn_65, mfn_66, mfn_67, mfn_68, mfn_69, mfn_70, mfn_71, mfn_72, mfn_73, mfn_74, mfn_75, mfn_76, mfn_77, mfn_78, mfn_79, mfn_80, mfn_81, mfn_82, mfn_83, mfn_84, mfn_85, mfn_86, mfn_87, mfn_88, mfn_89, mfn_90, mfn_91] ++ ([mfn_92, mfn_93, mfn_94, mfn_95, mfn_96, mfn_97, mfn_98, mfn_99, mfn_100, mfn_101, mfn_102, mfn_103, mfn_104, mfn_105, mfn_106, mfn_107, mfn_108, mfn_109, mfn_110, mfn_111, mfn_112, mfn_113, mfn_114, mfn_115, mfn_116, mfn_117, mfn_118, mfn_119, mfn_120, mfn_121, mfn_122, mfn_123] ++ [mfn_124])), fixedLimit := mLim, globals := mGlobals }
noncomputable def mmod_21 : HModule := { structs := mStructs, funcs := ([mfn_68, mfn_69, mfn_70, mfn_71, mfn_62, mfn_72, mfn_73, mfn_74, mfn_75, mfn_76, mfn_77, mfn_78, mfn_79, mfn_80, mfn_81, mfn_61, mfn_63, mfn_53, mfn_82, mfn_83, mfn_84, mfn_85, mfn_86, mfn_64, mfn_87, mfn_88, mfn_89, mfn_65, mfn_90, mfn_91, mfn_92, mfn_93] ++ ([mfn_94, mfn_95, mfn_96, mfn_97, mfn_98, mfn_99, mfn_100, mfn_101, mfn_102, mfn_103, mfn_66, mfn_104, mfn_105, mfn_106, mfn_107, mfn_108, mfn_109, mfn_110, mfn_111, mfn_112, mfn_67, mfn_113, mfn_114, mfn_115, mfn_116, mfn_117, mfn_118, mfn_119, mfn_120, mfn_121, mfn_122, mfn_123] ++ [mfn_124])), fixedLimit := mLim, globals := mGlobals }

noncomputable def unopt : Select.Handover := { module := mmod_21, initEntry := "contract_init_root_FeCodeScalar", runtimeEntry := "contract_runtime_root_FeCodeScalar" }

end Fe.Link2.O1v.FeCodeScalar
