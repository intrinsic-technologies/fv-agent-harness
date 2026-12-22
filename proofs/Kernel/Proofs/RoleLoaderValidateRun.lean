import Kernel.Proofs.RoleLoaderValidateScanCost
import Kernel.Proofs.RoleLoaderValidateScanStack
import Kernel.Proofs.FamilyExecPreValidate
import Kernel.Proofs.RoleLoaderValidateTable

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcRecovery.Load (ITrackP)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

abbrev stops (src : Addr) (m : Ram) : Prop :=
  (Scan.loopG src m (Count.value m).toNat).2 = true ∨
    (Scan.accG m (memLoad m 0x629598 64) (Count.value m).toNat).found = false

theorem runGK {s ret src info : Addr} {x y : View} (h : Caller s ret src info x)
    (a : Ready s src info x y)
    (cnt : 1 ≤ (Count.value y.ram).toNat ∧ (Count.value y.ram).toNat ≤ 16) :
    SlotModel.StackCopy.SCert (Scan.scanCostG src y.ram) y (fun z =>
      Frame (Scan.outside s) y.ram z.ram ∧
      ((¬ stops src y.ram ∧ ∃ acc, Scan.Complete s src info y.regs[0] (Count.value y.ram) acc z) ∨
        (stops src y.ram ∧ Scan.ScanRejected s info z))) := by
  have st : Inside Inputs s 160 := h.localArea.mono fun _ => .inl
  have ent := a.entry
  unfold stops
  rw [Scan.scanCostG,← ent]
  refine SlotModel.StackCopy.Rules.bind
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.start h a) ?_
  rintro z ⟨head,mem⟩
  have p0 := Scan.gseedA h (by omega) head mem
  refine SlotModel.StackCopy.Rules.bind
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.giterateA h cnt.2 p0 _
      (Nat.le_refl _)) fun u q => ?_
  by_cases sp : (Scan.loopG src y.ram (Count.value y.ram).toNat).2 = true
  · rw [ite_eq_left (Or.inl sp)]
    rw [ite_eq_left sp] at q
    refine SlotModel.StackCopy.SCert.weaken
      (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.rejectG st q.1 ?_)
      fun v r => ⟨by rw [r.2]; exact q.2,.inr ⟨.inl sp,r.1⟩⟩
    rw [Scan.errors_eq q.1]
    rintro ⟨_,d,_⟩
    rw [q.1.dil] at d
    exact absurd d (by decide)
  · have g : Scan.GPrefixA s src info y.regs[0] (Count.value y.ram) y.ram
        (Count.value y.ram).toNat u := by simpa [sp] using q
    have e : Scan.End s info false u := by
      have pos := g.position
      rw [ite_eq_left rfl] at pos
      exact pos
    by_cases f : (Scan.accG y.ram y.regs[0] (Count.value y.ram).toNat).found = false
    · rw [ite_eq_left (Or.inr f)]
      refine SlotModel.StackCopy.SCert.weaken
        (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.rejectG st e ?_)
        fun v r => ⟨by rw [r.2]; exact g.frame,.inr ⟨.inr f,r.1⟩⟩
      rw [Scan.errors_eq e]
      rintro ⟨_,_,fz⟩
      rw [g.values.low,f] at fz
      exact fz (by decide)
    · have hit : (Scan.accG y.ram y.regs[0] (Count.value y.ram).toNat).found = true := by
        simpa using f
      have nst : ¬ ((Scan.loopG src y.ram (Count.value y.ram).toNat).2 = true ∨
          (Scan.accG y.ram y.regs[0] (Count.value y.ram).toNat).found = false) := by
        rintro (c | c) <;> simp_all
      rw [ite_eq_right nst]
      refine .done ⟨g.frame,.inl ⟨nst,_,e,g.fixed,g.values,
        header_frame (Scan.scratch_frame h.low g.frame) a.magic,?_,g.bounds,hit⟩⟩
      have sz : elfSrcSize u.ram src = elfSrcSize y.ram src := by
        refine size_frame (g.frame.mono ?_) h.input.2.1 h.input.1
        intro q qa
        have := h.afterSp
        have := h.separate
        unfold Scan.outside Window
        unfold Window at qa
        omega
      rw [sz]
      refine table_frame (Scan.scratch_frame h.low g.frame) ⟨cnt.1,cnt.2,fun i hi => ?_⟩
      have ns := g.good i hi
      unfold Scan.rowStops at ns
      refine ⟨fun t => ns (.inl (.inl t)),fun t => ns (.inl (.inr t)),fun l => ?_⟩
      refine (Check.valid_iff _ _ _).mp ?_
      cases hv : Check.valid y.ram (phAt i) (elfSrcSize y.ram src)
      · exact absurd (.inr ⟨l,hv⟩) ns
      · exact hv

def img (x : View) (n : Nat) : Ram :=
  put (hdr x n) 0x6295c0 (tabLen x n)
    (fun j => SlotModel.FsRun.Read.fileByte x.ram n ((tabOff x n).toNat + j))

variable {w : InitialWorld} {i : Fin 16} {K D : Addr → Prop} {x y z f : View} {n : Nat}

theorem img_frame (bf : Body x n f) (tab : Tab x n f) (lenB : tabLen x n ≤ 896) :
    Frame (Staged (tabLen x n)) (img x n) f.ram := by
  intro p hp
  rcases hp with hp | hp
  · rw [bf.head p hp]
    unfold Window at hp
    have out : ¬ (0x6295c0 ≤ p.toNat ∧ p.toNat < 0x6295c0 + tabLen x n) := by omega
    rw [img,peek_put _ _ _ _ _ (by omega),ite_eq_right out]
  · unfold Window at hp
    have e : elfPhdrsAddr + bump (p.toNat - 0x6295c0) = p := by
      apply BitVec.eq_of_toNat_eq
      rw [show bump (p.toNat - 0x6295c0) = BitVec.ofNat 64 (p.toNat - 0x6295c0) from rfl,
        addr_sum _ _ (by simp only [elfPhdrsAddr,BitVec.reduceToNat]; omega)]
      simp only [elfPhdrsAddr,BitVec.reduceToNat]
      omega
    have t := tab (p.toNat - 0x6295c0) (by omega)
    rw [e] at t
    have inn : 0x6295c0 ≤ p.toNat ∧ p.toNat < 0x6295c0 + tabLen x n := by omega
    rw [t,img,peek_put _ _ _ _ _ (by omega),ite_eq_left inn]

theorem img_head (lenB : tabLen x n ≤ 896) : Frame (Window 0x629580 64) (hdr x n) (img x n) :=
  Frame.block _ _ _ _ (by omega) fun p hp => by unfold Window at hp; omega

theorem img_src (lenB : tabLen x n ≤ 896) :
    elfSrcSize (img x n) 0x123fec0 = elfSrcSize x.ram 0x123fec0 := by
  have f1 : Frame (Window 0x123fec0 24) x.ram (hdr x n) :=
    Frame.block _ _ _ _ (by decide) fun p hp => by unfold Window at hp; omega
  have f2 : Frame (Window 0x123fec0 24) (hdr x n) (img x n) :=
    Frame.block _ _ _ _ (by omega) fun p hp => by unfold Window at hp; omega
  exact size_frame (f1.trans f2) (by decide) (by decide)

def finCost (x : View) (n : Nat) : Nat :=
  Scan.scanCostG 0x123fec0 (img x n) + if stops 0x123fec0 (img x n) then 9 else 27

abbrev Done (x z : View) : Prop :=
  Failed x z ∨ Success 0x123fe00 0x201c12 0x123fec0 0x123fea8 x z

open Classical in
noncomputable def validateCost (x : View) (n : Nat) : Nat :=
  if (elfSrcSize x.ram 0x123fec0).toNat < 64 then 20
  else checkCost x n + if Header.Fields (hdr x n) then tableCost x n (finCost x n) else 9

structure ExecReturned (rs : Direct.ProcessRun.Regs) (z z' : View) : Prop where
  returned : SlotModel.ProcessRun.ExecPre.ValidateReturned rs z'
  result : z'.regs[0] = 0 ∨ z'.regs[0] = negEnoexec
  valid : z'.regs[0] = 0 → SlotModel.ProcessRun.ExecPre.ExecValidated z'.ram
  frame : Frame ExecKeep z.ram z'.ram
  r12 : z'.regs[12] = z.regs[12]
  r13 : z'.regs[13] = z.regs[13]
  r14 : z'.regs[14] = z.regs[14]
  r15 : z'.regs[15] = z.regs[15]

theorem Done.exec {rs : Direct.ProcessRun.Regs} {m : Ram}
    (at' : SlotModel.ProcessRun.ExecPre.AtValidate rs m n x) (d : Done x z) : ExecReturned rs x z := by
  rcases d with q | q
  · refine ⟨⟨q.pc,q.sp,q.bp.trans at'.bp,q.bx.trans at'.bx⟩,.inr q.result,fun e => ?_,
      Frame.execKeep q.frame,q.r12,q.r13,q.r14,q.r15⟩
    rw [q.result] at e
    exact absurd e (by decide)
  · exact ⟨⟨q.pc,by rw [q.sp]; decide,q.bp.trans at'.bp,q.bx.trans at'.bx⟩,.inl q.result,
      fun _ => Success.exec q,
      Frame.execKeep q.frame,q.r12,q.r13,q.r14,q.r15⟩

end Kernel.Proofs.Direct.ProcRecovery.Validate
