import Kernel.Proofs.UserCopyRunBootVa

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk
open Kernel.Proofs.Direct.UserCopy Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {m : Ram} {i : Fin 16} {s dst src len p va k q ret : Addr}
    {x y : View} {D : Addr → Prop}

theorem translate (pc : x.pc = lookupPC true) (c : Cursors s dst src len x)
    (slot : memLoad x.ram (s+12) 32 = BitVec.ofNat 32 i.val)
    (data : CallData i s x.ram) (hi : s.toNat + 80 ≤ 0x123fff8)
    (f : Frame (SlotInit.pages i) m x.ram) :
    Guard (3 + UserMap.translateCost m i (vaOf true dst src)) x
      (Translated true s dst src len (UserMap.translatePA m i (vaOf true dst src)) x) := by
  refine (Checked.UserCopy.Boot.Bulk.lookup pc c slot data hi).bind ?_
  intro y a
  have run := Checked.UserCopy.Boot.Map.translate_leaf a.toTranslateCaller
  rw [(UserMap.translate_frame _ (a.unchanged data f)).2] at run
  exact run.weaken fun _ t => a.resume data f c t

theorem prepare (h : Head m true i s dst src len x) (ne : len ≠ 0)
    (pa : UserMap.translatePA m i (vaOf true dst src) = p) (high : 2^32 ≤ p.toNat) :
    Guard (beforeCopy m i (vaOf true dst src)) x (Calling true s dst src len p x) := by
  have nz : p ≠ 0 := by intro eq; simp [eq] at high
  unfold beforeCopy
  refine (Checked.UserCopy.Boot.Bulk.test h.pc h.toCursors).bind ?_
  intro t r
  have data : CallData i s t.ram := r.mem.symm ▸ h.data
  have slot : memLoad t.ram (s+12) 32 = BitVec.ofNat 32 i.val := r.mem.symm ▸ h.slot
  have image : Frame (SlotInit.pages i) m t.ram := r.mem.symm ▸ h.image
  refine (Checked.UserCopy.Boot.Bulk.translate (r.pc.trans (ite_eq_right ne)) r.toCursors slot data h.hi image).bind ?_
  intro v a
  refine (Checked.UserCopy.Boot.Bulk.physical a.pc a.toCursors (a.result.trans pa)).bind ?_
  intro w b
  refine (Checked.UserCopy.Boot.Bulk.size b nz).bind ?_
  intro y c
  refine (Checked.UserCopy.Boot.Bulk.copyCall c high h.area h.data.bootBound).weaken ?_
  intro z call
  refine ⟨⟨v,call⟩,call.frame h.data ?_⟩
  rw [← r.mem]
  exact a.frame

theorem done (g : Progress true i va k q len s ret x len.toNat y)
    (h : Request m true i va len s ret x) (b : Buffers HighCert.Writable D true i k q len s x.ram) :
    Guard (2+9) y (Success true i va q len s ret x) := by
  have eq : len-bump len.toNat = 0 :=
    BitVec.eq_of_toNat_eq ((remaining (Nat.le_refl len.toNat)).trans (Nat.sub_self _))
  refine (Checked.UserCopy.Boot.Bulk.test g.pc g.toCursors).bind ?_
  intro z t
  refine (Checked.UserCopy.Boot.Bulk.finish h.toCaller (t.pc.trans (ite_eq_left eq)) t.sp t.bp
    (v := 0) (by rw [t.mem,g.code]) (by rw [t.mem]; exact g.words)).weaken ?_
  intro w r
  refine ⟨r.post (by rw [t.mem]; exact g.frame),?_,?_,?_⟩
  all_goals rw [r.mem,t.mem]
  · exact g.bytes
  · exact (g.buffers h.space b).backed
  · exact g.keep

end Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {s dst src len p a : Addr} {x y : View}
    {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem Calling.bootArgs (c : Calling true s dst src len p x y)
    (h : Transfer D J true s dst src len p p a x) :
    HighCopy.Caller (s-16) (memcpyRet true) (outArg true dst p) p (inArg true src p) a
      (count true dst src len) y ∧ HighCopy.Log J y.ram p a (count true dst src len) := by
  obtain ⟨_,call⟩ := c.atCall
  refine ⟨⟨call.toArgs,?_,?_,?_,fun _ => h.out,fun _ => h.apart⟩,?_⟩
  · exact fun _ => h.read.frame (c.frame.mono (separate_off h.spill))
  · exact fun _ => h.write.frame (c.frame.mono (separate_off h.out))
  · intro _
    have sp := h.spill
    unfold Separate at sp ⊢
    omega
  · intro k hk b e
    apply h.log k hk b
    rw [← c.frame _ (separate_off h.spill _ (h.read.window k hk))]
    exact e

end Kernel.Proofs.Direct.UserCopy.Bulk
