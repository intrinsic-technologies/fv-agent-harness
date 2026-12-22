import Kernel.Proofs.FsSyscallOpenChannels

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe (openFile slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds)
open Kernel.Proofs.Direct.FsRun (TableBytes Metadata Records poolWords)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (Scratch)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {rs : Direct.ProcessRun.Regs} {p : Fin 16} {d : Fin 32} {i : Nat} {u v z : View}
  {w : InitialWorld}

theorem chanBounds {q : Addr} (hq : ChanBytes q) : 0x20d000 ≤ q.toNat ∧ q.toNat < 0x222ae0 := by
  have r := TableBytes.records hq.1
  have nm := hq.2
  unfold Records at r
  unfold Metadata Window at nm
  omega

theorem chanOff {q : Addr} (hq : ChanBytes q) {s k : Nat}
    (safe : 0x222ae0 ≤ s ∨ s + k ≤ 0x20d000) : q.toNat + 1 ≤ s ∨ s + k ≤ q.toNat := by
  have := chanBounds hq
  omega

theorem rowApart {k : Nat} (hk : k < 128) {q : Addr} (hq : MadeKeep p d k q) :
    q.toNat + 1 ≤ 0x211d60 + 24*k ∨ 0x211d60 + 24*k + 24 ≤ q.toNat := by
  obtain ⟨⟨tb,nm⟩,_,row⟩ := hq
  have hp := p.isLt
  unfold Window at row
  rcases tb with md | ⟨j,hw⟩ | ⟨j,hw⟩ | ⟨r,hw⟩
  · exact absurd md nm
  · have := j.isLt
    unfold Window at hw
    omega
  · have := j.isLt
    unfold Window at hw
    omega
  · have := r.isLt
    unfold Window at hw
    omega

theorem fdApart {k : Nat} {q : Addr} (hq : MadeKeep p d k q) :
    q.toNat + 1 ≤ (fdAddr Direct.FsRun.lm p d).toNat ∨
      (fdAddr Direct.FsRun.lm p d).toNat + 3 ≤ q.toNat := by
  have e := fdNat p d
  have nf := hq.2.1
  unfold Window at nf
  omega

theorem outcomeChan (hi : i < 256) (out : Open.Mode.Outcome rs u poolWords i p d v)
    (fresh : slotNumber u.ram p d = 0) :
    OpenChan p u.ram v.ram := by
  have bounds := inodeAddr_bounds hi
  have stackChan : ∀ q : Addr, ChanBytes q → ∀ r ∈ Open.Mode.writes,
      q.toNat + 1 ≤ r.start ∨ r.start + r.size ≤ q.toNat := by
    intro q hq r hr
    simp only [Open.Mode.writes,List.mem_cons,List.not_mem_nil,or_false] at hr
    subst hr
    exact chanOff hq (.inl (by decide))
  match out with
  | .ok (k := k) _ post =>
    obtain ⟨t,af,hk,t2,rdy,cpl⟩ := post
    obtain ⟨y,ent,eff⟩ := af.effect
    have ro := ofileNat hk
    have f1 : Frame (MadeKeep p d k) u.ram t.ram := by
      refine frameOfWrites (af.frame hi) ?_
      intro q hq r hr
      simp only [Open.Mode.writes,Open.Ofile.changes,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact chanOff hq.1 (.inl (by decide))
      · exact chanOff hq.1 (.inl (by decide))
      · dsimp only
        rw [ro]
        exact rowApart hk hq
      · exact chanOff hq.1 (.inl (by dsimp only; omega))
    have f2 : Frame (MadeKeep p d k) t.ram t2.ram := by
      refine frameOfWrites rdy.frame ?_
      intro q hq r hr
      simp only [Open.Route.writes,Open.Truncate.changes,List.mem_cons,List.not_mem_nil,
        or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact chanOff hq.1 (.inl (by decide))
      · exact chanOff hq.1 (.inl (by decide))
      · exact chanOff hq.1 (.inl (by dsimp only; omega))
      · exact chanOff hq.1 (.inl (by decide))
      · exact chanOff hq.1 (.inl (by dsimp only; omega))
    have f3 : Frame (MadeKeep p d k) t2.ram v.ram := by
      rw [cpl.ram]
      refine frameOfWrites (Open.Publish.frame _ _ _ _ _) ?_
      intro q hq r hr
      simp only [Open.Publish.writes,List.mem_cons,List.not_mem_nil,or_false] at hr
      subst hr
      exact fdApart hq
    have rowY : openFile y.ram ⟨k,hk⟩ = openFile u.ram ⟨k,hk⟩ := by
      rw [ent.ram]
      have g : Frame (fun q : Addr => 0x211d60 + 24*k ≤ q.toNat ∧ q.toNat < 0x211d60 + 24*k + 12)
          u.ram (Open.Mode.stack u) := by
        refine frameOfWrites (Open.Mode.frame u) ?_
        intro q hq r hr
        simp only [Open.Mode.writes,List.mem_cons,List.not_mem_nil,or_false] at hr
        subst hr
        dsimp only
        omega
      exact rowKept g ⟨k,hk⟩ (fun q lo hi => ⟨lo,hi⟩)
    have rowV : openFile v.ram ⟨k,hk⟩ = openFile t.ram ⟨k,hk⟩ := by
      have g : Frame (fun q : Addr => 0x211d60 + 24*k ≤ q.toNat ∧ q.toNat < 0x211d60 + 24*k + 12)
          t.ram v.ram := by
        refine (frameOfWrites rdy.frame ?_).trans ?_
        · intro q hq r hr
          simp only [Open.Route.writes,Open.Truncate.changes,List.mem_cons,List.not_mem_nil,
            or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;>
            first | (dsimp only; omega) | (simp only [Kernel.Proofs.SymbolRegions.blkBitmapRegion]; omega)
        · rw [cpl.ram]
          refine frameOfWrites (Open.Publish.frame _ _ _ _ _) ?_
          intro q hq r hr
          simp only [Open.Publish.writes,List.mem_cons,List.not_mem_nil,or_false] at hr
          subst hr
          have e := FsRecovery.descriptor_nat p d
          have hp := p.isLt
          have hd := d.isLt
          dsimp only
          omega
      exact rowKept g ⟨k,hk⟩ (fun q lo hi => ⟨lo,hi⟩)
    obtain ⟨free,row⟩ := eff.row hi (k := ⟨k,hk⟩) rfl
    refine .inr ⟨d,⟨k,hk⟩,⟨(f1.trans f2).trans f3,by rw [← rowY]; exact free,?_,?_,fresh,?_⟩⟩
    · rw [cpl.ram]
      exact Open.Publish.slotRead _ _ _ _ _
    · rw [rowV,row]
      dsimp only
      rcases ent.kind with f | f <;> simp [Open.Ofile.args,f]
    · rw [cpl.ram,Direct.FsRun.marked,Direct.FsRecovery.kernel_flag_iff,Open.Publish.update,
        read_back _ _ _ (by decide) (by decide)]
      unfold Open.Publish.cloexec
      rw [BitVec.and_assoc]
      simp
  | .full _ _ post =>
    obtain ⟨t,af,ret⟩ := post
    rw [ret.ram]
    refine .inl (frameOfWrites (af.frame hi) ?_)
    intro q hq r hr
    simp only [Open.Mode.writes,Open.Ofile.changes,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact chanOff hq (.inl (by decide))
    · exact chanOff hq (.inl (by decide))
  | .undo _ _ post =>
    obtain ⟨t,t2,af,rb,ret⟩ := post
    rw [ret.ram]
    refine .inl ((frameOfWrites (af.frame hi) ?_).trans (frameOfWrites (rb.frame hi) ?_))
    · intro q hq r hr
      simp only [Open.Mode.writes,Open.Ofile.changes,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact chanOff hq (.inl (by decide))
      · exact chanOff hq (.inl (by decide))
    · intro q hq r hr
      simp only [Open.Rollback.writes,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact chanOff hq (.inl (by dsimp only; omega))
      · exact chanOff hq (.inl (by decide))
      · exact chanOff hq (.inl (by decide))
      · exact chanOff hq (.inl (by dsimp only; omega))
      · exact chanOff hq (.inl (by decide))

theorem chanKeep (q : Addr) (hq : ChanBytes q) : ChanKeep q := by
  unfold ChanKeep
  exact chanBounds hq

theorem OpenDone.chanOf (h : OpenDone w rs p z v) : OpenChan p z.ram v.ram := by
  rcases h.chan with fr | ⟨u,i,d,hi,fc,out,fresh⟩
  · exact .inl (fr.mono chanKeep)
  · exact (outcomeChan hi out fresh).pre (fc.mono chanKeep)

theorem chanInputs (q : Addr) (hq : ChanBytes q) : Inputs q :=
  Records.input (TableBytes.records hq.1)

theorem chanResolve (q : Addr) (hq : ChanBytes q) : Inputs q ∧ ¬ Scratch q := by
  refine ⟨chanInputs q hq,fun s => ?_⟩
  have := chanBounds hq
  unfold Scratch Window at s
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
