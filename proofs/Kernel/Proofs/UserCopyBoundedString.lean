import Kernel.Proofs.UserCopyBoundedSuccess

namespace Kernel.Proofs.Direct.SlotModel.Bounded
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

bounded_copy_rule UserCopy.Str.local_frame using wide
bounded_copy_rule UserCopy.Str.frame using wide
bounded_copy_rule UserCopy.Str.words using wide
bounded_copy_rule UserCopy.Str.branch using stores
bounded_copy_rule UserCopy.Str.start using wide
bounded_copy_rule UserCopy.Str.finish using wide
bounded_copy_rule UserCopy.Str.zero using wide
bounded_copy_rule UserCopy.Str.begin_loop using wide
bounded_copy_rule UserCopy.Str.advance using wide
bounded_copy_rule UserCopy.Str.exhausted using wide
bounded_copy_rule UserCopy.Str.fault using wide
bounded_copy_rule UserCopy.Str.back using wide
bounded_copy_rule UserCopy.Str.lookup using room
bounded_copy_rule UserCopy.Str.direct_map using plain
bounded_copy_rule UserCopy.Str.read_track using plain
bounded_copy_rule UserCopy.Str.store using stores
bounded_copy_rule UserCopy.Str.nul using plain

namespace UserCopy.Str
open Direct.UserCopy (CallData)
open Direct.UserCopy.Str (Live Translated Bounds Running Located lookupCost)
open Direct.UserMap (translatePA translateCost translate_frame offStack)
open Direct.UserCopy.Bulk (offCall)
structure Caller (W : Addr → Prop) (i : Fin 16) (s ret : Addr) (x : View) : Prop extends Bounds i s x where
  pc : x.pc = 0x205db0
  sp : x.regs[4] = s+56
  area : Inside (Wide W) s 64
  fetch : memLoad x.ram (s+56) 64 = ret
  target : ret.toNat < 2^30
  proc : x.regs[7] = Transport.proc .pinned i
  below : Inside (Workspace W) (s-16) 16
  output : Inside (Workspace W) x.regs[6] x.regs[1].toNat

variable {W : Addr → Prop} {m : Ram} {i : Fin 16} {s k ret : Addr} {x y : View} {j : Nat}

theorem translate (pc : y.pc = 0x205df0) (live : Live i s k x y)
    (data : CallData i s y.ram) (image : Frame (SlotInit.pages i) m y.ram)
    (area : Inside (Workspace W) (s-16) 16) :
    Cert W (3 + translateCost m i (x.regs[2]+k)) y
      (Translated i s k (translatePA m i (x.regs[2]+k)) x y) := by
  refine (lookup pc live data (splitRoom area).1).bind ?_
  intro z a
  have first := a.spill data
  have pages : Frame (SlotInit.pages i) m z.ram := by
    refine image.trans (first.mono ?_)
    intro q h
    have := (BootPT.slot_bounds i).1
    have := data.hi
    have := data.sub
    have lo := data.lo
    unfold SlotInit.pages Window at h
    unfold offCall Window
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp; omega
  have eq := translate_frame (x.regs[2]+k) pages
  have run := UserMap.translate_leaf a.toTranslateCaller (splitRoom area).2
  rw [eq.2] at run
  refine run.weaken ?_
  intro w t
  refine ⟨a.resume live t.sp t.regs,t.pc,t.result.trans eq.1,first.trans (t.frame.mono ?_)⟩
  intro q h
  unfold offStack
  rw [show s-8#64-8#64 = s-16 by simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]]
  unfold offCall Window at h
  unfold Window
  omega

theorem Running.locate (h : Running i s ret x j y) (c : Caller W i s ret x) :
    Cert W (lookupCost i x j) y (Located i s ret x j) := by
  refine (translate h.pc h.toLive (h.data c.toBounds) (h.pages c.toBounds) c.below).weaken ?_
  intro z r
  exact ⟨r.toLive,h.toState.called c.toBounds r.frame,r.pc,r.result,h.nonzero⟩

end UserCopy.Str

bounded_copy_rule UserCopy.Str.Caller.enter using wide
bounded_copy_rule UserCopy.Str.Caller.returned using wide
bounded_copy_rule UserCopy.Str.Located.miss using plain
bounded_copy_rule UserCopy.Str.Located.copy using plain
bounded_copy_rule UserCopy.Str.Written.nul using plain
bounded_copy_rule UserCopy.Str.Written.advance using plain
bounded_copy_rule UserCopy.Str.Written.full using plain
bounded_copy_rule UserCopy.Str.Written.more using plain
bounded_copy_rule UserCopy.Str.Empty.post using plain
bounded_copy_rule UserCopy.Str.loop using plain
bounded_copy_rule UserCopy.Str.copy_str_from_user using plain

namespace UserCopy.Str
open CopyGuard (Spill)
open Direct.UserCopy.Str (Post)

def Output (x : View) := Window x.regs[6].toNat x.regs[1].toNat

theorem copy {i : Fin 16} {s ret : Addr} {x : View}
    (h : SlotModel.UserCopy.Str.Caller i s ret x) :
    ∃ n, ∀ {D}, HighCert.Track (Spill x.regs[4]) D (fun p _ => Output x p)
      n x (Post i s ret x) := by
  obtain ⟨stk,area⟩ := frameBounds (n := 56) h.data.lo h.high h.sp h.area
  let W := fun p => Spill x.regs[4] p ∨ Output x p
  have req : Caller W i s ret x := by
    refine ⟨h.toBounds,h.pc,h.sp,?_,h.fetch,h.target,h.proc,?_,?_⟩
    · exact stk.mono fun _ hp => ⟨hp.1,fun q eq => .inl (hp.2 q eq)⟩
    · exact area.mono fun _ hp => ⟨hp.1,.inl hp.2⟩
    · exact ⟨h.output.1,h.output.2.1,fun p lo hi => ⟨h.output.2.2 p lo hi,.inr ⟨lo,hi⟩⟩⟩
  obtain ⟨n,run⟩ := copy_str_from_user req
  refine ⟨n,?_⟩
  intro D
  exact (run (D := D) (J := fun _ _ => False)).extend (fun _ _ hp => hp)
    (fun _ _ absurd => absurd.elim)

end UserCopy.Str
end Kernel.Proofs.Direct.SlotModel.Bounded
