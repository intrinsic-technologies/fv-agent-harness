import Kernel.Proofs.FamilyForkSuccessFrame
import Kernel.Proofs.RunGuardRecurringSurvivorFrame
import Kernel.Proofs.ProcessRunPendingKept

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr mode_nat mode_inside stateWord)
open Assembly.Slice (PeerState PeerImage PeerStatus)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m n : Ram} {i c v : Fin 16}

def SuccNM (i c : Fin 16) (q : Addr) : Prop := Inputs q ∧ OutsideCall i q ∧ ¬ SuccScratch i c q

theorem succ_off_records {q : Addr} (lo : 0x20d000 ≤ q.toNat) (hi : q.toNat < 0x222ae0)
    (nc : ¬ (0x20d210 + 912*c.val ≤ q.toNat ∧ q.toNat < 0x20d210 + 912*c.val + 912))
    (np : ¬ (0x20d1f4 ≤ q.toNat ∧ q.toNat < 0x20d1f8)) (nr : ¬ OfileRefs q)
    (ni : ¬ (0x20d210 + 912*i.val ≤ q.toNat ∧ q.toNat < 0x20d210 + 912*i.val + 512)) :
    ¬ SuccScratch i c q := by
  have lt := (SlotInit.bounds c 3 (by decide)).1
  have sb := (Kernel.Spec.Layout.c6iMetalLayout_slotBounds c).1
  rintro (hf | hc | hp | hr | hino | hl | hs)
  · rcases hf with hw | hreg
    · unfold Window at hw
      omega
    · exact ni (region_nat i hreg)
  · unfold Window at hc
    exact nc hc
  · unfold Window at hp
    exact np hp
  · exact nr hr
  · unfold Window at hino
    omega
  · unfold Direct.UserMap.leaves Window at hl
    omega
  · have := hs.1
    omega

theorem refs_below {q : Addr} (hi : q.toNat < 0x211d60) : ¬ OfileRefs q := by
  rintro ⟨j,hw⟩
  unfold Window at hw
  omega

theorem SuccNM.owner (fr : Frame (SuccNM i c) m n) :
    SlotModel.Schedule.owner n = SlotModel.Schedule.owner m := by
  apply fr.load (n := 32)
  refine ⟨fpuOwner.1,fpuOwner.2.1,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  refine ⟨(fpuOwner.2.2 p (by simpa using lo) (by simpa using hi)).input,?_,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · exact succ_off_records (by omega) (by omega) (by omega) (by omega) (refs_below (by omega))
      (by omega)

theorem SuccNM.mode (fr : Frame (SuccNM i c) m n) (u : Fin 16) (ne : u ≠ c) :
    memLoad n (modeAddr u) 32 = memLoad m (modeAddr u) 32 := by
  have different : u.val ≠ c.val := fun eq => ne (Fin.ext eq)
  apply fr.load
  have rd := mode_inside u
  refine ⟨rd.1,rd.2.1,?_⟩
  intro a lo hi
  have := u.isLt
  refine ⟨(rd.2.2 a lo hi).input,?_,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    rw [mode_nat] at lo hi
    by_cases same : u.val = i.val <;> omega
  · rw [mode_nat] at lo hi
    exact succ_off_records (by omega) (by omega) (by by_cases h : u.val ≤ c.val <;> omega)
      (by omega) (refs_below (by omega)) (by by_cases h : u.val = i.val <;> omega)

theorem SuccNM.controlWord (fr : Frame (SuccNM i c) m n) (v : Fin 16) (ne : v ≠ c)
    (off : Nat) (word : off = 728 ∨ off = 736) :
    memLoad n (fieldAddr v off) 64 = memLoad m (fieldAddr v off) 64 := by
  have different : v.val ≠ c.val := fun eq => ne (Fin.ext eq)
  have rd := field_workspace v (off := off) (n := 8) (by omega)
  apply fr.load
  refine ⟨rd.1,rd.2.1,?_⟩
  intro a lo hi
  have := v.isLt
  refine ⟨.inl (rd.2.2 a lo hi),?_,?_⟩
  · rw [field_nat v (by omega : off ≤ 912)] at lo hi
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases h : i.val ≤ v.val <;> omega
  · rw [field_nat v (by omega : off ≤ 912)] at lo hi
    exact succ_off_records (by omega) (by omega) (by by_cases h : v.val ≤ c.val <;> omega)
      (by omega) (refs_below (by omega)) (by by_cases h : i.val ≤ v.val <;> omega)

theorem SuccNM.survivor (fr : Frame (SuccNM i c) m n) (ni : v ≠ i) (nc : v ≠ c) :
    Frame (FaultDispatch.SurvivorBytes v) m n := by
  have di : v.val ≠ i.val := fun eq => ni (Fin.ext eq)
  have dc : v.val ≠ c.val := fun eq => nc (Fin.ext eq)
  have pv := RoleLoader.proc_nat v
  have := v.isLt
  apply fr.mono
  intro q hq
  have rg : 0x20d210 + 912*v.val ≤ q.toNat ∧ q.toNat < 0x20d210 + 912*v.val + 912 := by
    rcases hq with ((saved | saved) | fx | md) | idn
    all_goals first
      | (unfold Window at saved; rw [pv] at saved; omega)
      | (unfold Window at fx; rw [pv] at fx; omega)
      | (unfold Window at md; rw [pv] at md; omega)
      | (unfold ProcessRun.Orphan.identity Window at idn; omega)
  refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases h : i.val ≤ v.val <;> omega
  · exact succ_off_records (by omega) (by omega) (by by_cases h : v.val ≤ c.val <;> omega)
      (by omega) (refs_below (by omega)) (by by_cases h : i.val ≤ v.val <;> omega)

theorem SuccNM.context (fr : Frame (SuccNM i c) m n) (ni : v ≠ i) (nc : v ≠ c) :
    Frame (RoleLoader.ContextRegion v) m n :=
  (SuccNM.survivor fr ni nc).mono fun _ hp => .inl hp

theorem SuccNM.state (fr : Frame (SuccNM i c) m n) (nc : v ≠ c) :
    stateWord n v = stateWord m v := by
  have dc : v.val ≠ c.val := fun eq => nc (Fin.ext eq)
  have rd := role_inside v (off := 688) (by decide) (by decide)
  apply fr.load (n := 32)
  refine ⟨rd.1,rd.2.1,?_⟩
  intro a lo hi
  have hr := rd.2.2 a lo hi
  obtain ⟨j,hw⟩ := hr
  have := v.isLt
  have := j.isLt
  rw [field_nat v (by decide)] at lo hi
  refine ⟨.inl (role_workspace ⟨j,hw⟩),GuardBytes.outside (.inr ⟨j,hw⟩) i,?_⟩
  exact succ_off_records (by omega) (by omega) (by by_cases h : v.val ≤ c.val <;> omega)
    (by omega) (refs_below (by omega)) (by by_cases h : i.val ≤ v.val <;> omega)

theorem successPeers {x y : PlatformState} (h : PeerState i x)
    (fr : Frame (SuccNM i c) x.cpu.external y.cpu.external) (ne : i ≠ c)
    (fx : FxState.ValidSlot y.cpu.external i)
    (child : Transport.live ProcessRun.lm y c →
      PeerImage y.cpu.external c ∧ PeerStatus y.cpu.external c) :
    PeerState i y := by
  refine ⟨(SuccNM.owner fr).trans h.owned,(SuccNM.mode fr i ne).trans h.mode,
    ⟨(SuccNM.controlWord fr i ne 728 (.inl rfl)).trans h.active.root,?_,fx⟩,?_⟩
  · rw [SuccNM.controlWord fr i ne 736 (.inr rfl)]
    exact h.active.fsLow
  intro v nv live
  by_cases vc : v = c
  · subst vc
    exact child live
  have st := SuccNM.state fr vc
  have old : Transport.live ProcessRun.lm x v := by
    have eqf : ProcessRun.field x v ProcessRun.lm.procStateOff =
        ProcessRun.field y v ProcessRun.lm.procStateOff :=
      UInt32.toBitVec_inj.mp ((field_load x v (off := 688) (by decide)).symm.trans
        (st.symm.trans (field_load y v (off := 688) (by decide))))
    unfold ProcessRun.field at eqf
    unfold Transport.live at live ⊢
    first | (rw [eqf]; exact live) | (rw [← eqf]; exact live)
  obtain ⟨img,status⟩ := h.peer v nv old
  exact RunGuardCold.survivorStatus (SuccNM.context fr nv vc) st img status

theorem successPending (fr : Frame (SuccNM i c) m n) (free : stateWord m c ≠ 1) :
    SlotModel.NetRun.Denial.PendingKept i m n := by
  intro v ne run pend
  have vc : v ≠ c := by
    rintro rfl
    exact free run
  exact SlotModel.NetRun.Denial.Pending.survivor (SuccNM.survivor fr ne vc) pend

end Kernel.Proofs.Direct.SlotModel.SysTransition
