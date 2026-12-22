import Harness.Proofs.HighTextUtf8
import Harness.Proofs.HighTextStringField
import Harness.Proofs.HighTextActive

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine

theorem highText : HighText := by
  constructor
  · intro σ _ _ _ _ _ _ _ _ s bs site layout top scan under safe
    obtain ⟨t,ret,walk,_⟩ := Text.Checked.text_ret site layout top scan under safe
    exact ⟨t,ret,walk⟩
  · intro σ _ _ _ _ _ _ _ _ s p xs pat site args safe
    obtain ⟨t,done,walk,_⟩ := Eat.Checked.eat_ret site args safe
    exact ⟨t,done,walk⟩
  · intro σ _ _ _ _ _ _ _ _ c s t pc j n p xs pat h pin target invoke cur loc raw ptr len safe
    refine literalWalk ?_ h pin target invoke cur loc raw ptr len safe
    intro a q ys word site args secure
    obtain ⟨b,done,walk,_⟩ := Eat.Checked.eat_ret site args secure
    exact ⟨b,done,walk⟩
  · intro σ _ _ _ _ _ _ _ _ s p xs n allow site args cap small empty safe
    obtain ⟨t,parsed,walk,_⟩ := Field.Checked.string_field_ret site args cap small empty safe
    exact ⟨t,parsed,walk⟩

theorem protectedText : ProtectedText := by
  constructor
  · intro σ _ _ _ _ _ _ _ _ s bs site layout top scan under safe room away
    obtain ⟨t,ret,_,held⟩ := Text.Checked.text_ret site layout top scan under safe
    exact ⟨t,ret,held room away⟩
  · intro σ _ _ _ _ _ _ _ _ s p xs pat site args safe away
    exact Field.Checked.protectedEat site args safe away
  · intro σ _ _ _ _ _ _ _ _ s p xs n allow site args cap small empty safe away
    obtain ⟨t,parsed,_,held⟩ := Field.Checked.string_field_ret site args cap small empty safe
    exact ⟨t,parsed,held away⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
