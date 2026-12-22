import Kernel.Proofs.NmiEnter
import Kernel.Proofs.RunSecurity

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RunSecurity
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def clearFlags (f : Addr) : Addr :=
  RFLAGS_Type.setNT (RFLAGS_Type.setRF (RFLAGS_Type.setVM
    (RFLAGS_Type.setIF (RFLAGS_Type.setTF f 0) 0) 0) 0) 0

def nullStack (ss : Segment) : Segment :=
  {ss with
    selector := 0
    descriptor := Runtime.InitializedBits.ofValue 0
    descriptor_high := Runtime.InitializedBits.ofValue 0
    descriptor_valid := some false}

def tempSS (cpl : Int) (ss : Segment) : Segment :=
  if decide (0 < cpl) then nullStack ss else ss

theorem tempStack {ss : Segment} (cpl : Int) (h : ss.is_stack = some true) :
    (tempSS cpl ss).is_stack = some true := by
  unfold tempSS
  split <;> exact h

def enter (s : BusCpu) : BusCpu :=
  {Nmi.enter s with
    CS := kcs
    CPL := 0
    SS := tempSS s.CPL s.SS
    RFLAGS := clearFlags s.RFLAGS
    Event_Blocked := {s.Event_Blocked with STI_BLOCKING := false, NMI_BLOCKED := true}}

variable {w : InitialWorld} {e : PlatformEnv} {a b : PlatformState} {t : BusCpu}
variable {i : Fin 16} {k : Nat} {sig : SignalSchedule} {m : Ram} {S : Addr → Prop}

theorem flags_clear (f : Addr) :
    let x := clearFlags f
    x.extractLsb' 8 1 = 0 ∧ x.extractLsb' 9 1 = 0 ∧ x.extractLsb' 17 1 = 0 ∧
      x.extractLsb' 16 1 = 0 ∧ x.extractLsb' 14 1 = 0 := by
  dsimp only [clearFlags,RFLAGS_Type.setTF,RFLAGS_Type.setIF,RFLAGS_Type.setVM,
    RFLAGS_Type.setRF,RFLAGS_Type.setNT]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  all_goals
    have eq : j = 0 := by omega
    subst j
    simp only [BitVec.getLsbD_extractLsb',Nat.add_zero]
    repeat first
      | rw [getLsbD_setSlice_one_self _ _ _ (by decide)]
      | rw [getLsbD_setSlice_one _ _ _ _ (by decide)]
    rfl

theorem enter_bus (e : PlatformEnv) (a : PlatformState) :
    (enter (input e a)).external = InterruptFrame.pushed a.cpu (input e a).external :=
  Nmi.enter_bus e a

theorem enter_frame (e : PlatformEnv) (a : PlatformState) :
    Frame (fun p => ¬ NmiFrameBytes awsInterruptProfile p)
      a.cpu.external (enter (input e a)).external.ram :=
  InterruptFrame.frame a.cpu (input e a).external

theorem enter_system (e : PlatformEnv) (a : PlatformState) :
    SystemRegistersEq a.cpu (Nmi.image (enter (input e a))) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem enter_masked (e : PlatformEnv) (a : PlatformState) :
    (enter (input e a)).RFLAGS.extractLsb' 9 1 = 0 :=
  (flags_clear a.cpu.RFLAGS).2.1

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem enter_writes (hw : valid w) (e : PlatformEnv) (i : Fin 16)
    (free : b.cpu.Event_Blocked.NMI_BLOCKED = false) (arr : ∃ j ≤ k, sig j = some .nmi) :
    Writes w awsInterruptProfile sig k b i (enter (input e (raiseSignal (sig k) b))) := by
  have f := enter_frame e (raiseSignal (sig k) b)
  rw [(raised_fields (sig k) b).2.2.2.2.1] at f
  refine ⟨?_,f.mono (fun _ hp hit => InterruptFrame.off_nic hw hit hp),
    .inr ⟨rfl,.inr ⟨2,rfl⟩,f.mono (fun _ hp hit => hp.2.2 ⟨⟨free,rfl⟩,arr,hit⟩)⟩⟩
  rcases sig k with _ | (_ | _) <;> exact
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.RunNmi
