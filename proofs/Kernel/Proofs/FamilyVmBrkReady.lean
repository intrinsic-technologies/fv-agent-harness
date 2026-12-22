import Kernel.Proofs.FamilyVmAnswer
import Kernel.Proofs.FamilyVmBrkRun

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall AnswerWords GuardBytes
  PidStep slotNum current_load same_current OutsideCall raxCell rax_nat rax_field AtSchedule)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser UserResources PeerState PeerImage)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes role_inside field_nat field_load fieldAddr)
open Kernel.Proofs.Direct.UserAlloc (kept BrkBounds brkArea)
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.Schedule (cell procTF procTF_nat)
open SlotModel.UserAlloc.Brk (value)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {s : Fin 16} {p : Addr}

def BrkKeep (s : Fin 16) (p : Addr) : Prop :=
  OutsideCall s p ∧ kept s p ∧ offResult s p ∧ Inputs p

theorem lowB (inp : Inputs p) (lo : p.toNat < 0x123fe18)
    (tf : ¬ Window (0x20d410 + 912*s.val) 176 p)
    (cnt : ¬ Window (0x20d210 + 912*s.val + 0x2f0) 16 p) (usr : ¬ Window 0x62a980 8 p) :
    BrkKeep s p :=
  have h := keptAt inp lo tf cnt usr
  ⟨h.1,kept.low s lo cnt,h.2.2.1,inp⟩

theorem driverB (hp : RunService.DriverWord p) : BrkKeep s p := by
  have rg := hp.range
  have sl := s.isLt
  exact lowB hp.input (by omega) (by unfold Window; omega) (by unfold Window; omega)
    (by unfold Window; omega)

theorem tableB (hp : FsRun.TableBytes p) : BrkKeep s p := by
  have inp : Inputs p := hp.records.input
  have sl := s.isLt
  rcases hp with (h | h) | ⟨v,h⟩ | ⟨q,h⟩ | ⟨q,h⟩
  · unfold Window at h
    exact lowB inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)
  · exact lowB inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)
  · have vl := v.isLt
    unfold Window at h
    exact lowB inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)
  · have ql := q.isLt
    unfold Window at h
    exact lowB inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)
  · have ql := q.isLt
    unfold Window at h
    exact lowB inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)

theorem contextB {v : Fin 16} (ne : v ≠ s) (hp : RoleLoader.ContextRegion v p) : BrkKeep s p := by
  have inp : Inputs p := (RunGuardCold.survivorRegion ne hp).1.1.input
  have sl := s.isLt
  have vl := v.isLt
  have pv := RoleLoader.proc_nat v
  have nv : v.val ≠ s.val := fun h => ne (Fin.ext h)
  unfold RoleLoader.ContextRegion RoleLoader.SavedRegion Window at hp
  rw [pv] at hp
  exact lowB inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
    (by unfold Window; omega)

theorem ownB (hp : OwnWords s p) : BrkKeep s p := by
  have sl := s.isLt
  have inp : Inputs p := by
    apply FsRun.Records.input
    unfold FsRun.Records
    unfold OwnWords Window at hp
    omega
  unfold OwnWords Window at hp
  exact lowB inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
    (by unfold Window; omega)

def BrkResource (s : Fin 16) (p : Addr) : Prop :=
  Window 0x20d010 8 p ∨ ∃ v : Fin 16, Window (0x20d210 + 912*v.val + 688) 4 p ∨
    Window (0x20d210 + 912*v.val + 724) 4 p ∨ (v ≠ s ∧ brkArea v p)

theorem resourceB (hp : BrkResource s p) : BrkKeep s p := by
  have sl := s.isLt
  have inp : Inputs p := by
    apply FsRun.Records.input
    unfold FsRun.Records
    rcases hp with h | ⟨v,h | h | ⟨_,h⟩⟩ <;> (try have := v.isLt) <;>
      (try unfold brkArea at h) <;> unfold Window at h <;> omega
  rcases hp with h | ⟨v,h | h | ⟨ne,h⟩⟩
  · unfold Window at h
    exact lowB inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)
  · have vl := v.isLt
    unfold Window at h
    exact lowB inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)
  · have vl := v.isLt
    unfold Window at h
    exact lowB inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)
  · have vl := v.isLt
    have nv : v.val ≠ s.val := fun h => ne (Fin.ext h)
    unfold brkArea Window at h
    exact lowB inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
      (by unfold Window; omega)

theorem guardB (hp : GuardBytes p) : kept s p ∧ offResult s p := by
  have ra := rax_nat s
  rcases hp with cur | role
  · unfold Window at cur
    refine ⟨kept.low s (by omega) (by unfold Window; omega),?_⟩
    unfold offResult Window
    rw [ra]
    omega
  · refine ⟨kept.role s role,?_⟩
    obtain ⟨j,hj⟩ := role
    unfold offResult Window
    rw [ra]
    unfold Window at hj
    by_cases e : j = s
    · subst j
      omega
    · have : j.val ≠ s.val := fun he => e (Fin.ext he)
      omega

theorem trapB {k q : Nat} (hk : k < 22) (ne : k ≠ 14) (hq : q < 8) :
    kept s (cell (procTF s) k + BitVec.ofNat 64 q) ∧
      offResult s (cell (procTF s) k + BitVec.ofNat 64 q) := by
  have pos := cellByte s hk hq
  have ra := rax_nat s
  have sl := s.isLt
  refine ⟨kept.low s (by omega) (by unfold Window; omega),?_⟩
  unfold offResult Window
  rw [ra]
  omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
