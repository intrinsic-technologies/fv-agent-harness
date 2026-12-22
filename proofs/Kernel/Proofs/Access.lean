import Kernel.Proofs.Fetch
import Kernel.Proofs.Image

noncomputable section

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Inside (P : Addr → Prop) (a : Addr) (n : Nat) : Prop :=
  a.toNat+n ≤ 2^30 ∧ 0x100000 ≤ a.toNat ∧
  ∀ p : Addr, a.toNat ≤ p.toNat → p.toNat < a.toNat+n → P p

variable {a : Addr} {n : Nat} {P Q : Addr → Prop}
variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

theorem Inside.mono (h : Inside P a n) (sub : ∀ p, P p → Q p) : Inside Q a n :=
  ⟨h.1,h.2.1,fun p x y => sub p (h.2.2 p x y)⟩

theorem Inside.byte (h : Inside P a n) (i : Nat) (hi : i < n) :
    P (a + BitVec.ofNat 64 i) := by
  have := h.1
  exact h.2.2 _ (by rw [addr_sum _ _ (by omega)]; omega) (by rw [addr_sum _ _ (by omega)]; omega)

theorem Inside.apart (h : Inside P a n) (d : ∀ p, Q p → ¬ P p) : Apart Q a n := by
  have := h.1
  refine ⟨by omega,fun p hp => ?_⟩
  by_cases hx : a.toNat ≤ p.toNat ∧ p.toNat < a.toNat+n
  · exact (d _ hp (h.2.2 _ hx.1 hx.2)).elim
  · omega

def Encoded (pc : Addr) (bytes : List UInt8) : Prop :=
  inText pc ∧ pc.toNat + bytes.length ≤ 0x20bd97 ∧
    (List.range bytes.length).map (fun i => pinnedByte (pc.toNat-0x1ff000+i)) = bytes

instance (a : Addr) (bytes : List UInt8) : Decidable (Encoded a bytes) := by
  unfold Encoded inText; infer_instance

theorem Encoded.low {bytes} (h : Encoded a bytes) :
    a.toNat + bytes.length ≤ memoryLimit Uart.Bus := Nat.le_trans h.2.1 (by rw [bus_limit]; decide)

def CodeImage (m : Ram) : Prop :=
  ∃ cfg : Kernel.Proofs.NetworkConfig, @Immutable cfg m

theorem Immutable.codeImage [cfg : Kernel.Proofs.NetworkConfig] {m : Ram} (h : Immutable m) :
    CodeImage m := ⟨cfg,h⟩

theorem CodeImage.frame {m m' : Ram} (h : CodeImage m) (fr : Frame imm m m') :
    CodeImage m' := by
  obtain ⟨cfg,im⟩ := h
  letI := cfg
  exact ⟨cfg,im.frame fr⟩

theorem Encoded.bytes [Kernel.Proofs.NetworkConfig] [Bindings] {bytes} {s : BusCpu} (h : Encoded a bytes) (im : Immutable s.external.ram) :
    BytesAt s a bytes := by
  obtain ⟨⟨lo,_⟩,hi,he⟩ := h
  intro i hl
  have hx : pinnedByte (a.toNat-0x1ff000+i) = bytes[i] := by
    have k := congrArg (fun bs : List UInt8 => bs[i]?) he
    rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using hl : i < (List.range bytes.length).length),
      List.getElem_range,Option.map_some,List.getElem?_eq_getElem hl,Option.some.injEq] at k
    exact k
  have hk := peek_window (r := s.external.ram) (a := a.toNat) (n := bytes.length)
    (by omega) (by omega) (fun p x y => im p (.inl ⟨by omega,by omega⟩)) i hl
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hk
  rw [ofFile, ite_eq_right (by unfold configurable filterOffset; omega)] at hk
  exact ⟨by rw [addr_sum _ _ (by omega)]; omega,by rw [← hx]; exact hk⟩

theorem Encoded.fetch [Bindings] {bytes} {s : BusCpu} (h : Encoded a bytes) (im : CodeImage s.external.ram) :
    BytesAt s a bytes := by
  obtain ⟨cfg,code⟩ := im
  letI := cfg
  exact h.bytes code

end Kernel.Proofs.Direct
