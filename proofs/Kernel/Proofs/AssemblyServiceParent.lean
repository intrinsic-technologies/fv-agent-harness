import Kernel.Proofs.PrepMsrKillStores
import Kernel.Proofs.FamilyForkTameOrder
import Kernel.Proofs.AssemblyPidInitial
import Kernel.Proofs.FamilyForkTamePid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.Kill (stateWord parentWord pidWord role_words fieldEq)
open SlotModel.ProcessRun.Family (SuccessTameTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

def ServiceParent (m : Ram) : Prop :=
  ∀ i, stateWord m i ≠ 0 → parentWord m i ≠ 1 ∧ (i ≠ 0 → pidWord m i ≠ 1)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n initial : Nat}
  {b x y : PlatformState} {o : StepObs} {i p c : Fin 16} {m d : Ram} {R : Resume.Post}

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceParent.boot (slots : BootTable x) : ServiceParent x.cpu.external := by
  intro a used
  by_cases small : a.val < 3
  · obtain ⟨_,pp,fields⟩ := slots.role a small
    have parent : parentWord x.cpu.external a = 0 :=
      (field_load x a (off := 696) (by decide)).trans (congrArg UInt32.toBitVec pp)
    have idEq : pidWord x.cpu.external a = (a.val + 1).toUInt32.toBitVec :=
      (field_load x a (off := 692) (by decide)).trans (congrArg UInt32.toBitVec fields.pid)
    have ids : ∀ j : Fin 16, j.val < 3 → j ≠ 0 → (j.val+1).toUInt32.toBitVec ≠ 1 := by decide
    rw [parent,idEq]
    exact ⟨by decide,ids a small⟩
  exact (used ((field_load x a (off := 688) (by decide)).trans
    (congrArg UInt32.toBitVec (slots.free a (by omega))))).elim

theorem ServiceParent.first (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) :
    ServiceParent (traceWith e sig b k).cpu.external := by
  obtain ⟨⟨_,_,_,install⟩,_⟩ := Assembly.Slice.installedAtFirst hb (RunGuardCold.adminPath hb sig) first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,launch,_⟩ := install
  obtain ⟨_,_,_,_,_,scheduled,_,entry⟩ := launch.via
  exact .boot (scheduled.service.files.roles.frame
    (entry.frame.mono fun _ hp => PidRun.launchBytes (.inr hp))).table

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceParent.none (h : ServiceParent m) (a : Fin 16) (used : stateWord m a ≠ 0) :
    parentWord m a ≠ 1 := (h a used).1

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceParent.retain (h : ServiceParent m)
    (keep : ∀ a, stateWord d a ≠ 0 → stateWord m a ≠ 0 ∧ pidWord d a = pidWord m a ∧
      (parentWord d a = 0 ∨ parentWord d a = parentWord m a)) : ServiceParent d := by
  intro a used
  obtain ⟨old,idEq,parent⟩ := keep a used
  have prev := h a old
  rw [idEq]
  refine ⟨?_,prev.2⟩
  rcases parent with zero | same
  · rw [zero]; decide
  rw [same]
  exact prev.1

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceParent.frame (h : ServiceParent m) (fr : Frame RoleBytes m d) :
    ServiceParent d := by
  apply h.retain
  intro a used
  obtain ⟨st,pid,pp⟩ := role_words fr a
  exact ⟨fun zero => used (st.trans zero),pid,.inr pp⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceParent.store {off size : Nat} {v : BitVec size}
    (h : ServiceParent x.cpu.external) (write : ProcStore x y i off v)
    (fit : off + size/8 ≤ 912)
    (same : stateWord y.cpu.external i ≠ 0 → stateWord x.cpu.external i ≠ 0 ∧
      pidWord y.cpu.external i = pidWord x.cpu.external i ∧
      (parentWord y.cpu.external i = 0 ∨ parentWord y.cpu.external i = parentWord x.cpu.external i)) :
    ServiceParent y.cpu.external := by
  apply h.retain
  intro a used
  by_cases eq : i = a
  · subst a; exact same used
  have st : stateWord y.cpu.external a = stateWord x.cpu.external a :=
    fieldEq (write.apart fit (by decide) (by decide) (.inl eq)) (by decide)
  exact ⟨fun zero => used (st.trans zero),
    fieldEq (write.apart fit (by decide) (by decide) (.inl eq)) (by decide),
    .inr (fieldEq (write.apart fit (by decide) (by decide) (.inl eq)) (by decide))⟩

theorem ServiceParent.fork (h : ServiceParent x.cpu.external)
    (tick : SuccessTameTick w e sig b p c initial k x y o)
    (hw : valid w) (ne : p ≠ c) (other : p ≠ 0) (lo : 4 ≤ initial)
    (live : stateWord x.cpu.external p ≠ 0) : ServiceParent y.cpu.external := by
  intro a used
  have held (st : stateWord y.cpu.external a = stateWord x.cpu.external a)
      (idEq : pidWord y.cpu.external a = pidWord x.cpu.external a)
      (pp : parentWord y.cpu.external a = parentWord x.cpu.external a) :
      parentWord y.cpu.external a ≠ 1 ∧ (a ≠ 0 → pidWord y.cpu.external a ≠ 1) := by
    rw [idEq,pp]
    exact h a fun zero => used (st.trans zero)
  by_cases eq : a = c
  · subst a
    rcases tick.order used with ⟨st,idEq,pp⟩ | ⟨_,idEq,pp,_⟩
    · exact held st idEq pp
    rw [pp,(tick.otherWords hw ne).2.1]
    refine ⟨(h p live).2 other,?_⟩
    intro _ one
    rw [one] at idEq
    change 1 = initial at idEq
    exact (by decide : ¬ (4 ≤ (1 : Nat))) (idEq.symm ▸ lo)
  obtain ⟨st,idEq,pp⟩ := tick.otherWords hw eq
  exact held st idEq pp

end Kernel.Proofs.Direct.NetRun.DenialVisit
