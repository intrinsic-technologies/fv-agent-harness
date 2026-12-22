import Kernel.Proofs.HighCopySlotTransfers
import Kernel.Proofs.HighCertPublic

namespace Kernel.Proofs.Direct.SlotModel.HighCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Direct.HighCopy (PoolBacked offCall Post FillPost Zeroed cost high_stable input_stable low_read)
open Kernel.Proofs.Direct.SlotModel.HighCert (Track)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip20353a : Site 0x20353a (Form.call 0x39b1) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2035b9 : Site 0x2035b9 (Form.call 0x38a2) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

def PoolLog (w : InitialWorld) (p : Addr) (_ : UInt8) :=
  0x100000000 + 4096 * FsRun.keyPages w ≤ p.toNat ∧ p.toNat < 47 * 2^30

variable {w : InitialWorld} {x y z : View} {s pc target ret dst d a : Addr} {n : Nat}

theorem PoolLog.byte (span : FsRun.PoolSpan w dst d n) (i : Nat) (hi : i < n) (v : UInt8) :
    PoolLog w (d + bump i) v := by
  have := span.start
  have := span.stop
  unfold PoolLog bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem PoolLog.protects (hw : valid w) : Direct.HighCert.Protects w (PoolLog w) := by
  rintro p _ ⟨lo,hi⟩ (im | secret | outside)
  · unfold imm inText inRO at im
    omega
  · have := (payload_iff hw _ _).mp secret
    unfold FsRun.keyPages at lo
    omega
  · have := (outside_bounds hw outside).2.1
    omega

structure PoolEntry (s target ret : Addr) (x y : View) : Prop where
  pc : y.pc = target
  sp : y.regs[4] = s+8
  regs : KeepsRegs [4] x.regs y.regs
  ram : y.ram = memStore x.ram (s+8) ret

theorem PoolEntry.keep (c : PoolEntry s target ret x y) :
    ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome := by
  rw [c.ram]
  exact memStore_isSome _ _ _

theorem PoolEntry.source (c : PoolEntry s target ret x y) (sep : Separate s 16 a n)
    (i : Nat) (hi : i < n) : peek y.ram (a + bump i) = peek x.ram (a + bump i) := by
  rw [c.ram]
  obtain ⟨hs,ha,h⟩ := sep
  apply memStore_getElem?_of_ne
  intro j hj eq
  change j < 8 at hj
  have e := congrArg BitVec.toNat eq
  unfold bump at e
  have eight : (s+8).toNat = s.toNat + 8 := addr_sum s 8 (by omega)
  rw [addr_sum (s+8) j (by omega),eight,addr_sum a i (by omega)] at e
  omega

structure WriteFill (s dst d : Addr) (n : Nat) (x z : View) : Prop where
  pc : z.pc = 0x20353f
  sp : z.regs[4] = x.regs[4]
  ptr : z.regs[0] = dst
  regs : KeepsRegs [0,1] x.regs z.regs
  filled : Bytes z.ram d.toNat n (fun _ => 0)
  frame : Frame (offCall s d n) x.ram z.ram
  keep : ∀ p, (peek x.ram p).isSome → (peek z.ram p).isSome

structure WriteCopy (s dst d a : Addr) (n : Nat) (x z : View) : Prop where
  pc : z.pc = 0x2035be
  sp : z.regs[4] = x.regs[4]
  ptr : z.regs[0] = dst
  regs : KeepsRegs [0,1,7] x.regs z.regs
  copied : Direct.PrepCopy.Copied x.ram z.ram d a n
  frame : Frame (offCall s d n) x.ram z.ram
  keep : ∀ p, (peek x.ram p).isSome → (peek z.ram p).isSome

theorem PoolEntry.filled (c : PoolEntry s 0x206ef0 0x20353f x y)
    (sp : x.regs[4] = s+16) (stack : Inside Workspace s 16) (zero : x.regs[6] = 0)
    (post : FillPost s 0x20353f dst d n y z) : WriteFill s dst d n x z := by
  refine ⟨post.pc,post.sp.trans sp.symm,post.ptr,?_,?_,call_frame stack c.ram post.frame,
    fun p hp => post.keep _ (c.keep p hp)⟩
  · intro j hj keep
    by_cases h : j = 4
    · subst j; exact post.sp.trans sp.symm
    simp at keep
    exact (post.regs j hj (by simp [keep.1,keep.2,h])).trans (c.regs j hj (by simp [h]))
  · have val : Direct.Fill.value y = 0 := by
      unfold Direct.Fill.value
      rw [c.regs 6 (by decide) (by decide),zero]
      rfl
    have bytes := post.filled
    rw [val] at bytes
    exact bytes

theorem PoolEntry.copied (c : PoolEntry s 0x206e60 0x2035be x y)
    (sp : x.regs[4] = s+16) (stack : Inside Workspace s 16) (sep : Separate s 16 a n)
    (post : Post s 0x2035be dst d a n y z) : WriteCopy s dst d a n x z := by
  refine ⟨post.pc,post.sp.trans sp.symm,post.ptr,?_,?_,call_frame stack c.ram post.frame,
    fun p hp => post.keep _ (c.keep p hp)⟩
  · intro j hj keep
    by_cases h : j = 4
    · subst j; exact post.sp.trans sp.symm
    simp at keep
    exact (post.regs j hj (by simp [keep.1,keep.2.1,keep.2.2,h])).trans (c.regs j hj (by simp [h]))
  · intro i hi
    rw [post.copied i hi,c.source sep i hi]

theorem PoolEntry.fillCaller (c : PoolEntry s 0x206ef0 0x20353f x y)
    (stack : Inside Workspace s 16) (arg : x.regs[7] = dst) (len : x.regs[2] = bump n)
    (span : FsRun.PoolSpan w dst d n) (pool : PoolBacked x.ram) :
    FillCaller s 0x20353f dst d n y := by
  refine ⟨c.pc,c.sp,(c.regs 7 (by decide) (by decide)).trans arg,
    (c.regs 2 (by decide) (by decide)).trans len,fun _ => span.high,
    ((pool.keep c.keep).span (P := HighCert.Writable) span).present,stack,by decide,?_⟩
  rw [c.ram,word64_at]

theorem PoolEntry.copyCaller (c : PoolEntry s 0x206e60 0x2035be x y)
    (stack : Inside Workspace s 16) (arg : x.regs[7] = dst) (len : x.regs[2] = bump n)
    (src : x.regs[6] = a) (span : FsRun.PoolSpan w dst d n) (pool : PoolBacked x.ram)
    (inp : Inside Inputs a n) (pres : Direct.Present x.ram) (sep : Separate s 16 a n) :
    Caller s 0x2035be dst d a a n y := by
  have args : Args s 0x2035be dst a n y := by
    refine ⟨c.pc,c.sp,(c.regs 7 (by decide) (by decide)).trans arg,
      (c.regs 6 (by decide) (by decide)).trans src,(c.regs 2 (by decide) (by decide)).trans len,
      stack,by decide,?_⟩
    rw [c.ram,word64_at]
  have dest := (pool.keep c.keep).span (P := HighCert.Writable) span
  rw [← Direct.HighCopy.kvaddr span.high] at args dest ⊢
  exact args.low_high dest ((low_read inp pres).keep c.keep) (by unfold Separate at sep ⊢; omega)

end Kernel.Proofs.Direct.SlotModel.HighCopy
