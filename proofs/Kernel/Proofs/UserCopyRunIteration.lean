import Kernel.Proofs.UserCopyRunMemcpy
import Kernel.Proofs.HighCopy

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def beforeCopy (m : Ram) (i : Fin 16) (va : Addr) :=
  2 + ((3 + UserMap.translateCost m i va) + (3 + (6 + 9)))

def cycleCost (m : Ram) (i : Fin 16) (va len : Addr) :=
  beforeCopy m i va + (HighCopy.cost (chunk va len) + 6)

structure Head (m : Ram) (wr : Bool) (i : Fin 16) (s dst src len : Addr) (x : View) : Prop extends
    Cursors s dst src len x where
  pc : x.pc = loopPC wr
  slot : memLoad x.ram (s+12) 32 = BitVec.ofNat 32 i.val
  data : CallData i s x.ram
  hi : s.toNat + 80 ≤ 0x123fff8
  area : Inside Workspace (s-16) 16
  image : Frame (SlotInit.pages i) m x.ram

structure Calling (wr : Bool) (s dst src len p : Addr) (x z : View) : Prop where
  atCall : ∃ y, ToCopy wr s dst src len p y z
  frame : Frame (offCall s) x.ram z.ram

variable {m : Ram} {wr : Bool} {i : Fin 16} {s dst src len p d a : Addr} {x y z u : View}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat}

theorem ToCopy.frame (c : ToCopy wr s dst src len p y z) (data : CallData i s x.ram)
    (f : Frame (offCall s) x.ram y.ram) : Frame (offCall s) x.ram z.ram := by
  have lo := data.lo
  have hi := data.hi
  have sub : (s-8).toNat+8 = s.toNat := data.sub
  have top : (s-16).toNat+16 = s.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp; omega
  rw [c.mem]
  refine Frame.afterWrite _ _ _ f (by omega) ?_
  intro q h l r
  unfold offCall Window at h
  omega

theorem prepare (h : Head m wr i s dst src len x) (ne : len ≠ 0)
    (pa : UserMap.translatePA m i (vaOf wr dst src) = p) (high : 2^32 ≤ p.toNat) :
    Cert (beforeCopy m i (vaOf wr dst src)) x (Calling wr s dst src len p x) := by
  have nz : p ≠ 0 := by intro eq; simp [eq] at high
  unfold beforeCopy
  refine (test h.pc h.toCursors).bind ?_
  intro t r
  have data : CallData i s t.ram := r.mem.symm ▸ h.data
  have slot : memLoad t.ram (s+12) 32 = BitVec.ofNat 32 i.val := r.mem.symm ▸ h.slot
  have image : Frame (SlotInit.pages i) m t.ram := r.mem.symm ▸ h.image
  refine (translate (r.pc.trans (ite_eq_right ne)) r.toCursors slot data h.hi image).bind ?_
  intro v a
  refine (physical a.pc a.toCursors (a.result.trans pa)).bind ?_
  intro w b
  refine (size b nz).bind ?_
  intro y c
  refine (copyCall c high h.area).weaken ?_
  intro z call
  refine ⟨⟨v,call⟩,call.frame h.data ?_⟩
  rw [← r.mem]
  exact a.frame

structure Transfer (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (wr : Bool) (s dst src len p d a : Addr) (x : View) : Prop where
  read : HighCert.Read x.ram (inArg wr src p) a (count wr dst src len)
  write : HighCert.Store x.ram (outArg wr dst p) d (count wr dst src len)
  spill : Separate (s-16) 16 a (count wr dst src len)
  out : Separate (s-16) 16 d (count wr dst src len)
  apart : Separate d (count wr dst src len) a (count wr dst src len)
  source : HighCopy.Stable D a (count wr dst src len)
  dest : HighCopy.Stable D d (count wr dst src len)
  log : HighCopy.Log J x.ram d a (count wr dst src len)

theorem separate_off (sep : Separate (s-16) 16 a n) (q : Addr) (h : Window a.toNat n q) :
    offCall s q := by
  unfold offCall Window
  unfold Separate at sep
  unfold Window at h
  omega

theorem Calling.invoke (c : Calling wr s dst src len p x y)
    (h : Transfer D J wr s dst src len p d a x) :
    HighCert.Track D J (HighCopy.cost (count wr dst src len)) y
      (HighCopy.Post (s-16) (memcpyRet wr) (outArg wr dst p) d a (count wr dst src len) y) := by
  obtain ⟨t,call⟩ := c.atCall
  refine HighCopy.memcpy_track ⟨call.toArgs,?_,?_,?_,fun _ => h.out,fun _ => h.apart⟩
    h.source h.dest ?_
  · exact fun _ => h.read.frame (c.frame.mono (separate_off h.spill))
  · exact fun _ => h.write.frame (c.frame.mono (separate_off h.out))
  · intro _
    have sp := h.spill
    unfold Separate at *
    omega
  · intro k hk b e
    apply h.log k hk b
    rw [← c.frame _ (separate_off h.spill _ (h.read.window k hk))]
    exact e

structure Step (wr : Bool) (s dst src len d a : Addr) (x y : View) : Prop extends
    Cursors s (dst+bump (count wr dst src len)) (src+bump (count wr dst src len))
      (len-bump (count wr dst src len)) y where
  pc : y.pc = loopPC wr
  frame : Frame (fun q => offCall s q ∧ ¬ Window d.toNat (count wr dst src len) q) x.ram y.ram
  copied : PrepCopy.Copied x.ram y.ram d a (count wr dst src len)
  keep : ∀ q, offCall s q → (peek x.ram q).isSome → (peek y.ram q).isSome

theorem Calling.step (c : Calling wr s dst src len p x y)
    (h : Transfer D J wr s dst src len p d a x)
    (post : HighCopy.Post (s-16) (memcpyRet wr) (outArg wr dst p) d a (count wr dst src len) y z)
    (r : Advanced wr s dst src len z u) : Step wr s dst src len d a x u := by
  refine ⟨r.toCursors,r.pc,?_,?_,?_⟩
  · rw [r.mem]
    refine (c.frame.mono (fun _ hp => hp.1)).trans (post.frame.mono ?_)
    intro q hq
    refine ⟨hq.2,?_⟩
    have := hq.1
    unfold offCall Window at this
    unfold Window
    omega
  · intro j hj
    rw [r.mem,post.copied j hj,c.frame _ (separate_off h.spill _ (h.read.window j hj))]
  · intro q outside present
    rw [r.mem]
    apply post.keep
    rw [c.frame q outside]
    exact present

theorem cycle (h : Head m wr i s dst src len x) (ne : len ≠ 0)
    (pa : UserMap.translatePA m i (vaOf wr dst src) = p) (high : 2^32 ≤ p.toNat)
    (t : Transfer D J wr s dst src len p d a x) :
    HighCert.Track D J (cycleCost m i (vaOf wr dst src) len) x (Step wr s dst src len d a x) := by
  unfold cycleCost
  refine (HighCert.Track.ofDirect (prepare h ne pa high)).bind ?_
  intro y c
  refine (c.invoke t).bind ?_
  intro z post
  obtain ⟨_,call⟩ := c.atCall
  have nz : p ≠ 0 := by intro eq; simp [eq] at high
  exact HighCert.Track.ofDirect ((advance (call.resume post) nz).weaken fun _ r => c.step t post r)

end Kernel.Proofs.Direct.UserCopy.Bulk
