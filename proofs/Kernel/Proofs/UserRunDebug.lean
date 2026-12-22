import Kernel.Proofs.UserRunFinish
import Kernel.Proofs.UserInstrStrong
import Kernel.Proofs.UserStateMapped
import Kernel.Proofs.UserStateLeaf
import Kernel.Proofs.UserStateDescriptor
import Kernel.Proofs.UserRunBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement Kernel.Spec.World
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {i : Fin 16} {s t : BusCpu} {a : PlatformState} {e : PlatformEnv}

def Before (e : PlatformEnv) (a : PlatformState)
    (result : UserInstr.Result Unit) (update : BusCpu → BusCpu) : Prop :=
  letI : Bindings := bindAt e a
  ∀ bus es,
    let v := {input e a with external := bus, traceEventsRev := es}
    Deferred v ∧ (Check_Debug_Traps v.Branch_Taken).run (resetStepFields v) = (result,update v)

abbrev CanFetch (e : PlatformEnv) (a : PlatformState) : Prop :=
  Before e a (.ok ()) debugged

abbrev DebugTrap (e : PlatformEnv) (a : PlatformState) : Prop :=
  Before e a (.error (.raised (.Exception_Info UserFault.debugInfo))) debugException

omit [Kernel.Proofs.NetworkConfig] in
theorem Before.actual {r : UserInstr.Result Unit} {f : BusCpu → BusCpu} (h : Before e a r f) :
    letI : Bindings := bindAt e a
    let v := input e a
    Deferred v ∧ (Check_Debug_Traps v.Branch_Taken).run (resetStepFields v) = (r,f v) :=
  h (input e a).external (input e a).traceEventsRev

omit [Kernel.Proofs.NetworkConfig] in
theorem Before.alternate {r : UserInstr.Result Unit} {f : BusCpu → BusCpu} (h : Before e a r f)
    (st : UInt8) (m : Ram) (es : Events) :
    letI : Bindings := bindAt e a
    let v := UserInstr.perturb (input e a) st m es
    Deferred v ∧ (Check_Debug_Traps v.Branch_Taken).run (resetStepFields v) = (r,f v) :=
  h ⟨m,st,[],[]⟩ (a.cpu.traceEventsRev ++ es)

structure Fetched [Bindings] (i : Fin 16) (s : BusCpu) (r : UserInstr.Result Unit) (t : BusCpu) : Prop where
  run : Fetch_And_Execute.run s = some (r,t)
  post : UserInstr.StrongExit i s r t
  replay : ∀ st m es, AgreeOn (UserInstr.ReadSet i) m s.external.ram →
    UserInstr.StackSupport s.external.ram m →
    ∃ u, Fetch_And_Execute.run (UserInstr.perturb s st m es) = some (r,u) ∧
      UserInstr.ReplayWith es t u s.external.ram m ∧
      UserInstr.StrongExit i (UserInstr.perturb s st m es) r u

omit [Kernel.Proofs.NetworkConfig] in
theorem fetched [Bindings] (h : UserInstr.StrongReplay i s) : ∃ r t, Fetched i s r t := by
  obtain ⟨r,t,run,post,rep⟩ := h
  exact ⟨r,t,run,post,rep⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem fetch_gap {msg : String} (h : CanFetch e a) (slot : UserState.OnSlot i a)
    (f : @Fetched (bindAt e a) i (fetchInput (input e a)) (.error (.externalFailure msg)) t) :
    Synchronous i e a := by
  letI : Bindings := bindAt e a
  have tag : msg.startsWith "unimplemented feature: " = true := by
    cases f.post.1 with
    | gap ok => exact ok
  have first := h.actual
  refine .inl ⟨raw_gap slot.user.cpl slot.user.cs tag
    (step_external first.1 first.2 f.run),?_⟩
  intro st m es view stack
  obtain ⟨u,run,_,_⟩ := f.replay st m es view stack
  have alt := h.alternate st m es
  rw [← fetchInput_perturb] at run
  exact ⟨msg,u,step_external alt.1 alt.2 run,tag⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem ok_fields (h : UserInstr.FetchExit i s (.ok ()) t) :
    UserInstr.Post i (UserInstr.ramCpu s) t ∧ In64BitMode t ∧
      (t.CPL = 0 → t.Branch_Taken = true) := by
  cases h with
  | ok post mode branch _ _ => exact ⟨post,mode,branch⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem fetch_normal (h : CanFetch e a)
    (f : @Fetched (bindAt e a) i (fetchInput (input e a)) (.ok ()) t) :
    Synchronous i e a ∧ BusStep e a (normalExit (input e a) t) := by
  letI : Bindings := bindAt e a
  obtain ⟨post,mode,branch⟩ := ok_fields f.post.1
  have first := h.actual
  have step : BusStep e a (normalExit (input e a) t) :=
    step_normal first.1 first.2 f.run mode
  refine ⟨.inr ⟨_,step,normal_post _ (fetchInput_post post) branch,?_⟩,step⟩
  intro st m es view stack
  let v := UserInstr.perturb (input e a) st m es
  obtain ⟨u,run,rel,next⟩ := f.replay st m es view stack
  rw [← fetchInput_perturb] at run next
  obtain ⟨last,mode',branch'⟩ := ok_fields next.1
  have alt := h.alternate st m es
  have adjusted := normal_post v (fetchInput_post last) branch'
  refine ⟨normalExit v u,step_normal alt.1 alt.2 run mode',
    normal_replay (input e a) v rfl rel,?_⟩
  exact adjusted

end Kernel.Proofs.Direct.UserRun
