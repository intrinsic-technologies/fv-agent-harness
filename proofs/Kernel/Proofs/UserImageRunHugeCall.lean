import Kernel.Proofs.UserImageRunLocals
import Kernel.Proofs.UserImageRunChunks
import Kernel.Proofs.NanoTimeSysForms

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open HighCert (Track)
open UserRun (SlotBacked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

theorem ip20bd2e : Site 0x20bd2e (Form.addLoad64 0x4c 6 (.base 5 (.d8 0xc8))) :=
  ⟨Form.addLoad64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.addLoad64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

variable {s d : Fin 16} {x y : View} {m : Ram} {i : Nat}

theorem large_add (d : Fin 16) (i : Nat) :
    (bump i <<< 21) + large d 0 = large d i := by
  have shift : bump i <<< 21 = bump (i*hugePageSize) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    exact (BitVec.ofNat_mul i hugePageSize).symm
  rw [shift,BitVec.add_comm,large,large,Nat.zero_mul,Nat.add_zero,BitVec.add_assoc,bump_add]

theorem LargeRegs.prepare (r : LargeRegs s d i x) (hs : i < hugePages s)
    (pc : x.pc = 0x20bd1a) (word : x.regs[15] = large s i ||| 0xe7#64)
    (w : LargeWords s d x.ram) :
    Cert 7 x (fun y => y.pc = 0x20bd40 ∧ ChunkRegs s d i 0 y ∧ y.ram = x.ram) := by
  have bp : x.regs[5] = 0x123feb0#64 := r.bp
  have shl (old : StatusFlags) (of af : Bool) (n : Nat) (v : Addr) :
      (shlSpec old of af n v).1 = v <<< n := rfl
  apply Cert.atPc pc
  image_large_mask [word]
  reg_step ip20bd24 with [UserMap.and64,UserMap.and_value,word,mask_large s hs]
  image_large_shift []
  reg_step ip20bd2e with [Form.addLoad64,bp,r.index,shl,w.base,large_add]
  · direct_bounds
  reg_step ip20bd32 with [PrepCert.Form.xor32X]
  image_large_pad []
  apply Cert.done
  refine ⟨rfl,⟨?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  all_goals simp [r.sp,bp,r.index,r.base,bump]

def publishLarge (m : Ram) (d : Fin 16) (i : Nat) : Ram :=
  memStore m (flat d 35 i) (large d i ||| 0xe7#64)

theorem LargeWords.publish (w : LargeWords s d m) (hi : i < 16384) :
    LargeWords s d (publishLarge m d i) := by
  have bounds := LeafPos.addr_bounds ⟨true,i,hi⟩ d
  have low : 0x1c10000 ≤ (flat d 35 i).toNat := bounds.2.1
  have up : (flat d 35 i).toNat + 8 ≤ 0x2090000 := bounds.2.2
  refine w.frame (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_)
  intro p hp lo _
  unfold locals Window at hp
  omega

theorem ChunkRegs.publish (r : ChunkRegs s d i 512 x) (hi : i < 16384)
    (pc : x.pc = 0x20bd61) (w : LargeWords s d x.ram) :
    Cert 6 x (fun y => y.pc = 0x20bcf0 ∧ LargeRegs s d i y ∧
      y.ram = publishLarge x.ram d i) := by
  have bp : x.regs[5] = 0x123feb0#64 := r.bp
  have dst := flat_valid d (.inr rfl) hi
  have remain := w.publish hi
  have src := remain.src
  have limit := remain.limit
  unfold publishLarge flat at src limit
  unfold flat at dst
  apply Cert.atPc pc
  image_large_store [bp,w.dst,r.base,r.index,scaled]
  image_large_restore [bp,r.index,scaled,src,limit]
  apply Cert.done
  refine ⟨rfl,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [r.sp,bp,r.index,r.dst,publishLarge,flat]

theorem Chunks.words (h : Chunks s d i x 512 y) (hd : i < hugePages d)
    (w : LargeWords s d x.ram) : LargeWords s d y.ram := by
  apply w.frame (h.copied.frame.mono ?_)
  intro p hp
  have high := (large_slice d hd).high.lo
  unfold locals Window at hp
  unfold untouched Window
  omega

def hugeCost : Nat := 7 + (2584*512 + 6)

theorem LargeRegs.copy (r : LargeRegs s d i x) (hs : i < hugePages s) (hd : i < hugePages d)
    (pc : x.pc = 0x20bd1a) (word : x.regs[15] = large s i ||| 0xe7#64)
    (w : LargeWords s d x.ram) (ne : s ≠ d)
    (parent : SlotBacked x.ram s) (child : SlotBacked x.ram d) :
    Track (fun _ => False) (journal d) hugeCost x (fun y =>
      y.pc = 0x20bcf0 ∧ LargeRegs s d i y ∧ ∃ m,
        Transfer (large d i) (large s i) 0x200000 x.ram m ∧ y.ram = publishLarge m d i) := by
  refine (Track.ofDirect (r.prepare hs pc word w)).bind (k := 2584*512 + 6) ?_
  rintro z ⟨ip,regs,ram⟩
  refine (copy_chunks ne hs hd (ram.symm ▸ parent) (ram.symm ▸ child) ip regs).bind
    (k := 6) fun t post => ?_
  have restored := post.words hd (ram.symm ▸ w)
  have copy := post.copied
  rw [ram] at copy
  have bound := Nat.lt_of_lt_of_le hd (hugePages_bound d)
  exact Track.ofDirect ((post.toChunkRegs.publish bound post.pc restored).weaken fun _ q =>
    ⟨q.1,q.2.1,t.ram,copy,q.2.2⟩)

end Kernel.Proofs.Direct.UserImage
