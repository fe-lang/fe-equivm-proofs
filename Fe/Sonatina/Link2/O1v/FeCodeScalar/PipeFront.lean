import Fe.Sonatina.Stage3.Steps.PipeData

namespace Fe.Link2.O1v.FeCodeScalar

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

noncomputable def front : Early.Front.Rec :=
  { constref := [(.step ({ steps := [], dropped := { init := [], runtime := [] }, added := { init := [], runtime := [] } })), (.step ({ steps := [], dropped := { init := [], runtime := [] }, added := { init := [], runtime := [] } })), (.step ({ steps := [], dropped := { init := [], runtime := [] }, added := { init := [], runtime := [] } })), (.step ({ steps := [], dropped := { init := [], runtime := [] }, added := { init := [], runtime := [] } })), (.step ({ steps := [], dropped := { init := [], runtime := [] }, added := { init := [], runtime := [] } })), (.step ({ steps := [], dropped := { init := [], runtime := [] }, added := { init := [], runtime := [] } }))], constData := (.step ({ changed := { init := [], runtime := [] }, declsInit := none, declsRuntime := none })), objectCombine := (.step ({ init := [], runtime := [] })), objOutParam := (.step ({ init := [], runtime := [] })), objByvalAbi := (.step ({ init := [], runtime := [] })), objAbiElide := (.step ({ init := [], runtime := [] })), objLoadStore := (.step ({ init := [], runtime := [] })), objLower := (.step ({ changed := { init := [], runtime := [] }, declsInit := none, declsRuntime := none })) }

end Fe.Link2.O1v.FeCodeScalar
