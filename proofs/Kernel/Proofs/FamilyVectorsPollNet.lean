import Kernel.Proofs.FamilyVectorsPollLoop
import Kernel.Proofs.FamilyVectorsPollStack

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {i : Fin 16} {t : Addr} {k : Nat} {x y z : View}

def canNet (m : Ram) : BitVec 32 := memLoad m 0x20d4d0#64 32

theorem proc_ne (ni : i ≠ 0) : Schedule.procAddr i ≠ 0x20d210 := by
  change BitVec.ofNat 64 (0x20d210 + 912 * i.val) ≠ _
  intro e
  have h := congrArg BitVec.toNat e
  have := i.isLt
  rw [addr_nat (by omega)] at h
  apply ni
  apply Fin.ext
  change i.val = 0
  simp at h
  omega

theorem proc_zero : Schedule.procAddr 0 = 0x20d210 := rfl

theorem netCheck (pc : y.pc = 0x20879d) (proc : y.regs[14] = Schedule.procAddr i) :
    Cert 3 y (fun z => z.pc = (if i = 0 then 0x2087ab else 0x208760) ∧
      KeepsRegs [1] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip20879d with []
  slot_step ip2087a2 with [proc]
  refine Cert.jcc ip2087a9 0x208760 0x2087ab (by decide) rfl (by decide) rfl (.done ⟨?_,?_,rfl⟩)
  · by_cases z0 : i = 0
    · subst z0
      simp [StatusFlags.ofRFLAGS_store,cmp_ne,proc_zero] <;> first | rfl | skip
    · have ne := proc_ne z0
      simp [StatusFlags.ofRFLAGS_store,cmp_ne,z0] <;> first | rfl | exact ne | skip
  · intro j hj k
    simp at k
    simp [Ne.symm k]

theorem netOff (pc : y.pc = 0x2087ab) (off : canNet y.ram = 0) :
    Cert 2 y (fun z => z.pc = 0x208760 ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
  have hc : memLoad y.ram 0x20d4d0#64 32 = canNet y.ram := rfl
  apply Cert.atPc pc
  slot_step ip2087ab with [Direct.ProcessRun.cmpDword,hc]
  · exact (proc_inside 0 (off := 0x2c0) (k := 4) (by decide)).mono fun _ => Workspace.input
  refine Cert.jcc ip2087b2 0x208760 0x2087b4 (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp [StatusFlags.ofRFLAGS_store,cmp_eq,off] <;> first | rfl | skip

def netCost (i : Fin 16) : Nat := if i = 0 then (4+3)+(3+2) else (4+3)+3

theorem Head.probeNet (h : Head t k y) (st : Stack t) (hk : k < 32)
    (proc : y.regs[14] = Schedule.procAddr i) (isnet : fdWord t k y.ram = 0x400)
    (deny : i = 0 → canNet y.ram = 0) : Cert (netCost i) y (Probed y) := by
  have pos : (fdWord t k y.ram).msb = false := by rw [isnet]; rfl
  have common : Cert (4+3) y (fun z => z.pc = 0x20879d ∧ KeepsRegs [0,1,2,3] y.regs z.regs ∧
      z.ram = y.ram) := by
    refine (h.fetch st hk).bind fun z1 f => ?_
    refine (f.classify h st hk pos).weaken fun z2 c => ⟨?_,?_,?_⟩
    · rw [c.pc,ite_eq_left isnet]
    · exact (keeps f.keep (by decide)).trans (keeps c.keep (by decide))
    · exact c.ram
  by_cases z0 : i = 0
  · rw [show netCost i = (4+3)+(3+2) by simp [netCost,z0]]
    have off := deny z0
    refine (common.bind fun z2 q => ?_)
    have proc2 : z2.regs[14] = Schedule.procAddr i := (q.2.1 14 (by decide) (by decide)).trans proc
    refine (netCheck q.1 proc2).bind fun z3 r => ?_
    have pc3 : z3.pc = 0x2087ab := by rw [r.1,ite_eq_left z0]
    have off3 : canNet z3.ram = 0 := by rw [r.2.2,q.2.2]; exact off
    refine (netOff pc3 off3).weaken fun z s => ⟨s.1,?_,?_⟩
    · exact (q.2.1.trans (keeps r.2.1 (by decide))).trans (same_regs s.2.1)
    · rw [s.2.2,r.2.2,q.2.2]
  · rw [show netCost i = (4+3)+3 by simp [netCost,z0]]
    refine (common.bind fun z2 q => ?_)
    have proc2 : z2.regs[14] = Schedule.procAddr i := (q.2.1 14 (by decide) (by decide)).trans proc
    refine (netCheck q.1 proc2).weaken fun z r => ⟨?_,?_,?_⟩
    · rw [r.1,ite_eq_right z0]
    · exact q.2.1.trans (keeps r.2.1 (by decide))
    · rw [r.2.2,q.2.2]

theorem Head.stepWith {n : Nat} (h : Head t k y) (st : Stack t) (hk : k < 32)
    (pr : Cert n y (Probed y)) : Cert (n + (1 + 5)) y (Stepped t k y) := by
  refine pr.bind fun z1 q => ?_
  have bp : z1.regs[5] = t - 8 := (q.keep 5 (by decide) (by decide)).trans h.bp
  have idx : z1.regs[12] = bump k := (q.keep 12 (by decide) (by decide)).trans h.idx
  refine (store st hk q.pc bp idx).bind fun z2 r => ?_
  obtain ⟨pc2,regs2,v,ram2⟩ := r
  refine (Borrow.poll_step pc2).weaken fun z3 a => ⟨?_,?_,?_,?_⟩
  · rw [a.pc,regs2,idx,bump_succ,
      (q.keep 13 (by decide) (by decide))]
  · rw [a.index,regs2,idx,bump_succ]
  · intro j hj nm
    rw [a.keep j hj (by simp at nm ⊢; omega),regs2]
    exact q.keep j hj (by simp at nm ⊢; omega)
  · have a0 := st.arr_nat (8*k+6) (by omega)
    rw [a.ram,ram2,← q.ram]
    refine Frame.afterWrite _ _ v (.refl _) (by have := st.hi; omega) ?_
    intro p hp lo hi
    apply hp
    refine ⟨k,hk,?_⟩
    rw [a0] at lo hi
    omega

theorem AtScan.scanWith {ret : Addr} (h : AtScan i t ret x y) (st : Stack t) (ne : count x ≠ 0)
    (small : (count x).toNat ≤ 32) (c : Nat → Nat)
    (probe : ∀ {j : Nat} {z : View}, j < (count x).toNat → Head t j z →
      KeepsRegs [0,1,2,3,12,15] y.regs z.regs → Frame (fun p => ¬ RevField t p) y.ram z.ram →
      Cert (c j) z (Probed z)) :
    Cert (rangeCost (fun j => c j + (1 + 5)) 0 (count x).toNat) y (fun z => z.pc = 0x20886a ∧
      Scanned i t ret z.regs[15] x z ∧ Frame (fun p => ¬ RevField t p) y.ram z.ram) := by
  have nz : 0 ≠ (count x).toNat := fun e => ne (BitVec.eq_of_toNat_eq (by rw [← e]; rfl))
  have l0 : Loop t (count x).toNat y 0 y := by
    refine ⟨?_,h.bp,fun _ => ?_,?_,KeepsRegs.refl _ _,.refl _⟩
    · rw [h.pc,ite_eq_right ne,ite_eq_right nz]
    · rw [h.index ne]; rfl
    · rw [h.size]; unfold bump; simp
  have body : ∀ {j : Nat} {z : View}, j < (count x).toNat → Loop t (count x).toNat y j z →
      Cert (c j + (1 + 5)) z (Loop t (count x).toNat y (j+1)) := by
    intro j z hj l
    have hk : j < 32 := by omega
    have head : Head t j z := ⟨by rw [l.pc,ite_eq_right (by omega)],l.bp,l.idx hj⟩
    refine (head.stepWith st hk (probe hj head l.keep l.frame)).weaken fun w s => ⟨?_,?_,?_,?_,?_,?_⟩
    · have inj := bump_inj (Nat.lt_of_le_of_lt small (by decide))
        (Nat.lt_of_le_of_lt (show j+1 ≤ 32 by omega) (by decide))
      rw [s.pc,l.size]
      by_cases e : j + 1 = (count x).toNat
      · rw [ite_eq_left (inj.mpr e.symm),ite_eq_left e]
      · rw [ite_eq_right (fun h => e (inj.mp h).symm),ite_eq_right e]
    · exact (s.keep 5 (by decide) (by decide)).trans l.bp
    · intro _; exact s.idx
    · exact (s.keep 13 (by decide) (by decide)).trans l.size
    · exact l.keep.trans s.keep
    · exact l.frame.trans s.frame
  have run := Cert.iterateSum (Loop t (count x).toNat y) (fun j => c j + (1 + 5))
    body (count x).toNat (by omega) l0
  refine run.weaken fun z l => ⟨?_,⟨h.toSaved.after_scan st l.frame,?_,l.bp,?_,rfl⟩,l.frame⟩
  · rw [l.pc,ite_eq_left rfl]
  · exact (l.keep 4 (by decide) (by decide)).trans h.sp
  · exact (l.keep 14 (by decide) (by decide)).trans h.proc

def entryCost (i : Fin 16) (t : Addr) (m : Ram) (j : Nat) : Nat :=
  if fdWord t j m = 0x400 then netCost i else probeCost i t j m

theorem canNet_keep (st : Stack t) {m n : Ram} (fr : Frame (fun p => ¬ RevField t p) m n) :
    canNet n = canNet m :=
  fr.load (st.far_inside ((proc_inside 0 (off := 0x2c0) (k := 4) (by decide))) (by decide))

theorem AtScan.scanDenied {ret : Addr} (h : AtScan i t ret x y) (st : Stack t)
    (ne : count x ≠ 0) (small : (count x).toNat ≤ 32) (deny : i = 0 → canNet y.ram = 0)
    (goods : ∀ j < (count x).toNat, PipeGood i t j y.ram) :
    Cert (rangeCost (fun j => entryCost i t y.ram j + (1 + 5)) 0 (count x).toNat) y
      (fun z => z.pc = 0x20886a ∧ Scanned i t ret z.regs[15] x z ∧
        Frame (fun p => ¬ RevField t p) y.ram z.ram) := by
  refine h.scanWith st ne small _ fun {j z} hj head keep fr => ?_
  have hk : j < 32 := by omega
  have proc : z.regs[14] = Schedule.procAddr i := (keep 14 (by decide) (by decide)).trans h.proc
  have hfd := fd_keep st hk fr
  by_cases isnet : fdWord t j y.ram = 0x400
  · rw [show entryCost i t y.ram j = netCost i by simp [entryCost,isnet]]
    exact head.probeNet st hk proc (by rw [hfd]; exact isnet)
      (fun z0 => by rw [canNet_keep st fr]; exact deny z0)
  · obtain ⟨ce,good⟩ := probeCost_keep st hk (goods j hj) fr
    rw [show entryCost i t y.ram j = probeCost i t j y.ram by unfold entryCost; rw [ite_eq_right isnet],← ce]
    exact head.probeAt st hk proc (by rw [hfd]; exact isnet) good

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
stack_read Borrow.Poll.AtScan.scanDenied

end Kernel.Proofs.Direct.SlotModel.StackCopy
