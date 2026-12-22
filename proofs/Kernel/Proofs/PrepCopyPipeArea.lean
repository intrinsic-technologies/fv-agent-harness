import Kernel.Proofs.FsRunBootPipes
import Kernel.Proofs.SlotModel
import Kernel.Proofs.PrepCopyLoop

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def delta (p : Fin 16) : Addr := bump (0x1018*p.val)
def base (p : Fin 16) := pipeAddr FsRun.lm p.val
def headAddr (p : Fin 16) := base p + 12
def countAddr (p : Fin 16) := base p + 16
def dataAddr (p : Fin 16) := base p + 24
def buf : Addr := 0x629980
def head (m : Ram) (p : Fin 16) := memLoad m (headAddr p) 32
def count (m : Ram) (p : Fin 16) := memLoad m (countAddr p) 32
def ring (p : Fin 16) (start : BitVec 32) (i : Nat) : Addr :=
  dataAddr p + bump ((start.toNat + i) % 4096)

variable (p : Fin 16)

theorem base_delta : base p = 0x212960 + delta p :=
  BitVec.ofNat_add 0x212960 (0x1018*p.val)

theorem head_delta : delta p + 0x21296c#64 = headAddr p := by
  rw [headAddr,base_delta,BitVec.add_comm 0x212960,BitVec.add_assoc]
  rfl

theorem count_delta : delta p + 0x212970#64 = countAddr p := by
  rw [countAddr,base_delta,BitVec.add_comm 0x212960,BitVec.add_assoc]
  rfl

theorem data_delta (u : Addr) : delta p + u + 0x212978#64 = dataAddr p + u := by
  rw [BitVec.add_assoc,BitVec.add_comm u,← BitVec.add_assoc,dataAddr,base_delta,
    BitVec.add_comm 0x212960,BitVec.add_assoc (delta p) 0x212960]
  rfl

theorem head_back : countAddr p + 0xfffffffffffffffc#64 = headAddr p := by
  rw [headAddr,countAddr,BitVec.add_assoc]
  rfl

theorem head_nat : (headAddr p).toNat = 0x21296c + 0x1018*p.val := by
  have h : (base p).toNat = 0x212960 + 0x1018*p.val := FsRun.pipe_nat p.isLt
  have e : (headAddr p).toNat = (base p).toNat + 12 := addr_sum _ 12 (by omega)
  omega

theorem count_nat : (countAddr p).toNat = 0x212970 + 0x1018*p.val := by
  have h : (base p).toNat = 0x212960 + 0x1018*p.val := FsRun.pipe_nat p.isLt
  have e : (countAddr p).toNat = (base p).toNat + 16 := addr_sum _ 16 (by omega)
  omega

theorem data_nat : (dataAddr p).toNat = 0x212978 + 0x1018*p.val := by
  have h : (base p).toNat = 0x212960 + 0x1018*p.val := FsRun.pipe_nat p.isLt
  have e : (dataAddr p).toNat = (base p).toNat + 24 := addr_sum _ 24 (by omega)
  omega

theorem ring_nat (v : BitVec 32) (i : Nat) :
    (ring p v i).toNat = (dataAddr p).toNat + (v.toNat+i)%4096 := by
  have := data_nat p
  exact addr_sum _ _ (by omega)

theorem ring_ne (v : BitVec 32) {i j : Nat} (lt : i < j) (hi : j < 4096) :
    (ring p v i).toNat ≠ (ring p v j).toNat := by
  rw [ring_nat,ring_nat]
  omega

theorem buf_nat {i : Nat} (hi : i < 4096) : (buf + bump i).toNat = 0x629980 + i :=
  addr_sum buf i (by unfold buf; simp; omega)

theorem head_inside : Inside SlotModel.Workspace (headAddr p) 4 := by
  unfold Inside
  rw [head_nat]
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

theorem count_inside : Inside SlotModel.Workspace (countAddr p) 4 := by
  unfold Inside
  rw [count_nat]
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

theorem ring_inside (v : BitVec 32) (i : Nat) :
    Inside SlotModel.Workspace (ring p v i) 1 := by
  unfold Inside
  rw [ring_nat,data_nat]
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

theorem buf_inside {i : Nat} (hi : i < 4096) : Inside SlotModel.Workspace (buf + bump i) 1 := by
  unfold Inside
  rw [buf_nat hi]
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

theorem narrow (i : Nat) : (bump i).setWidth 32 = BitVec.ofNat 32 i := by
  unfold bump
  rw [BitVec.setWidth_ofNat_of_le (by decide)]

theorem low32 (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by simp

theorem mask (v : BitVec 32) (i : Nat) :
    ((v + BitVec.ofNat 32 i) &&& 0xfff#32).setWidth 64 = bump ((v.toNat+i)%4096) := by
  have div : 2^12 ∣ 2^32 := ⟨2^20,by decide⟩
  have key : (0xfff#32).toNat = 2^12-1 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_and,key,Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ div,bump,BitVec.toNat_ofNat]
  change ((v.toNat + i % 4294967296) % 4096) % 18446744073709551616 = _
  omega

theorem ring_ea (v : BitVec 32) (i : Nat) :
    delta p + (((v.setWidth 64 + bump i).setWidth 32 &&& 0xfff#32).setWidth 64) +
      0x212978#64 = ring p v i := by
  rw [BitVec.setWidth_add _ _ (by decide),narrow,low32,mask,data_delta]
  rfl

theorem ring_address (v : BitVec 32) (i : Nat) :
    delta p + (((v.setWidth 64 + bump i).setWidth 32).setWidth 64 &&& 0xfff#64) +
      0x212978#64 = ring p v i := by
  simpa using ring_ea p v i

end Kernel.Proofs.Direct.PrepCopy.Pipe
