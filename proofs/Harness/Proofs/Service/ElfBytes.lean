import Harness.Proofs.SpecSupport.Images.Service
import Harness.Proofs.Startup.Sites
import Harness.Spec.Service.Http

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

noncomputable section
namespace JobChannel.HTTPS.Agent.ServiceElf
open Harness.Spec (Deployment)
open Harness.Spec.Images.Service (Field fieldAt fieldByte referenceByte)
open JobChannel.Harness (literal)
open Kernel.Spec.Elf JobChannel.Startup X86 X86.Machine X86.UserProcess X86Proofs

private theorem fields {img : ByteArray} (r : ∀ n, baByte img n = atOffset n) :
    base img = entry.toNat ∧ offset img = 0x1000 ∧ fileSize img = 0x26d6b := by
  simp only [base,offset,fileSize,ph,baU64LE,baU32LE,baU16LE,r]
  decide +kernel

theorem address : base image = entry.toNat := (fields byte).1
theorem origin : offset image = 0x1000 := (fields byte).2.1
theorem width : fileSize image = 0x26d6b := (fields byte).2.2

theorem sectionAtExact {n : Nat} {bs : List UInt8}
    (ok : n + bs.length ≤ 0x26d6b ∧ ∀ i : Fin bs.length, atOffset (0x1000+(n+i.val)) = bs[i.val]) :
    Slice image n bs := by
  refine ⟨by rw [width]; exact ok.1,?_⟩
  intro i
  rw [byte,origin]
  exact ok.2 i

abbrev StaticBytes (n : Nat) (bs : List UInt8) : Prop :=
  ∀ i : Fin bs.length,
    fieldAt (0x1000 + (n + i.val)) = none ∧
    referenceByte (0x1000 + (n + i.val)) = bs[i.val]

private theorem unchanged {n : Nat} {bs : List UInt8}
    (hi : n + bs.length ≤ 0x2d498) (ok : StaticBytes n bs) (i : Fin bs.length) :
    atOffset (0x1000 + (n + i.val)) = bs[i.val] := by
  have bound : 0x1000 + (n + i.val) < count := by
    change _ < 242968
    omega
  unfold atOffset Harness.Spec.Images.Service.atOffset
  rw [ite_eq_left bound, (ok i).1]
  exact (ok i).2

theorem sectionAt {n : Nat} {bs : List UInt8}
    (ok : n + bs.length ≤ 0x26d6b ∧ StaticBytes n bs) :
    Slice image n bs :=
  sectionAtExact ⟨ok.1, unchanged (Nat.le_trans ok.1 (by decide)) ok.2⟩

private theorem patched {n m : Nat} {f : Field}
    (bound : 0x1000 + n + m ≤ count)
    (slots : ∀ i : Fin m, fieldAt (0x1000 + (n + i.val)) = some (f, i.val))
    (i : Nat) (hi : i < m) :
    atOffset (0x1000 + (n + i)) = fieldByte f i := by
  have ok : 0x1000 + (n + i) < count := by omega
  have slot := slots ⟨i, hi⟩
  unfold atOffset Harness.Spec.Images.Service.atOffset
  rw [ite_eq_left ok, slot]

theorem mov1519 : Slice image 0x1519 (0x48 :: 0xa1 :: immBytes 64 0x10002d490) :=
  sectionAt (by decide +kernel)

theorem mov152b : Slice image 0x152b (0x48 :: 0xa1 :: immBytes 64 0x10002d488) :=
  sectionAt (by decide +kernel)

theorem mov1539 : Slice image 0x1539 (0x48 :: 0xa1 :: immBytes 64 0x10002d480) :=
  sectionAt (by decide +kernel)

theorem slice_code {σ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    {n : Nat} {raw : List UInt8} {s : X86.State σ}
    (mapped : Mapped image s) (actual : Slice image n raw) :
    CodeIn (codeRange (pcAt n) raw) s := by
  intro x hx
  obtain ⟨i,rfl⟩ := (mem_codeRange_iff ..).mp hx
  obtain ⟨bound,content⟩ := actual
  have code := mapped (n + i.val) (by omega)
  rw [address,content i] at code
  change (entry + BitVec.ofNat 64 (n + i.val)).toNat < memoryLimit σ ∧
    MemoryLayout.CodeByte s.external (entry + BitVec.ofNat 64 (n + i.val)) raw[i.val] at code
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at code
  exact code

def RoSlice (n : Nat) (bs : List UInt8) : Prop :=
  0x27000 ≤ n ∧ n + bs.length ≤ 0x2d498 ∧
  ∀ i : Fin bs.length, atOffset (0x1000 + (n+i.val)) = bs[i.val]

instance (n : Nat) (bs : List UInt8) : Decidable (RoSlice n bs) := by
  unfold RoSlice
  infer_instance

theorem roStatic {n : Nat} {bs : List UInt8}
    (ok : 0x27000 ≤ n ∧ n + bs.length ≤ 0x2d498 ∧ StaticBytes n bs) :
    RoSlice n bs :=
  ⟨ok.1, ok.2.1, unchanged ok.2.1 ok.2.2⟩

theorem roAppend {a b : List UInt8} {i j : Nat}
    (h : RoSlice i a) (k : RoSlice j b) (len : i+a.length = j) :
    RoSlice i (a ++ b) := by
  obtain ⟨lo,_,left⟩ := h
  obtain ⟨_,hi,right⟩ := k
  refine ⟨lo,by rw [List.length_append]; omega,?_⟩
  intro u
  have lt : u.val < a.length+b.length := Nat.lt_of_lt_of_eq u.isLt List.length_append
  by_cases before : u.val < a.length
  · rw [List.getElem_append_left before]
    exact left ⟨_,before⟩
  · rw [List.getElem_append_right (Nat.le_of_not_lt before),
      show i+u.val=j+(u.val-a.length) by omega]
    exact right ⟨u.val-a.length,by omega⟩

private theorem roField {n m : Nat} {bs : List UInt8}
    (f : Field) (len : bs.length = m)
    (data : ∀ j, fieldByte f j = (bs[j]?).getD 0)
    (bounds : 0x27000 ≤ n ∧ n + m ≤ 0x2d498)
    (slots : ∀ i : Fin m, fieldAt (0x1000 + (n + i.val)) = some (f, i.val)) :
    RoSlice n bs := by
  have limit : 0x1000 + n + m ≤ count := by
    change _ ≤ 242968
    have := bounds.2
    omega
  refine ⟨bounds.1, by rw [len]; exact bounds.2, ?_⟩
  intro i
  rw [patched limit slots i.val (by rw [← len]; exact i.isLt), data,
    List.getElem?_eq_getElem i.isLt, Option.getD_some]

private theorem roWord {n : Nat} (f : Field) (v : BitVec 64)
    (data : ∀ j, fieldByte f j = Deployment.octet v j)
    (bounds : 0x27000 ≤ n ∧ n + 8 ≤ 0x2d498)
    (slots : ∀ i : Fin 8, fieldAt (0x1000 + (n + i.val)) = some (f, i.val)) :
    RoSlice n (immBytes 64 v) := by
  have limit : 0x1000 + n + 8 ≤ count := by
    change _ ≤ 242968
    have := bounds.2
    omega
  refine ⟨bounds.1, by rw [immBytes_length]; exact bounds.2, ?_⟩
  rintro ⟨j, hj⟩
  have hi : j < 8 := by rw [immBytes_length] at hj; exact hj
  change atOffset (0x1000 + (n+j)) = (immBytes 64 v)[j]
  rw [patched limit slots j hi, data]
  simp only [immBytes, List.getElem_map, List.getElem_range]
  apply UInt8.toNat_inj.mp
  simp [Deployment.octet, immByte, BitVec.extractLsb'_toNat, Nat.toUInt8]

theorem roFirstWord : RoSlice 0x2d480 (immBytes 64 Deployment.firstWord) :=
  roWord .firstWord _ (fun _ => rfl) (by decide) (by decide +kernel)

theorem roMiddleWord : RoSlice 0x2d488 (immBytes 64 Deployment.middleWord) :=
  roWord .middleWord _ (fun _ => rfl) (by decide) (by decide +kernel)

theorem roLastWord : RoSlice 0x2d490 (immBytes 64 Deployment.lastWord) :=
  roWord .lastWord _ (fun _ => rfl) (by decide) (by decide +kernel)

theorem roHost : RoSlice 0x27156 (Deployment.host ++ [0]) :=
  roAppend (roField .tlsName Deployment.hostLength (fun _ => rfl) (by decide) (by decide +kernel))
    (roStatic (n := 0x27164) (by decide +kernel)) (by rw [Deployment.hostLength])

theorem roAuthority : RoSlice 0x27800 Deployment.host :=
  roField .authority Deployment.hostLength (fun _ => rfl) (by decide) (by decide +kernel)

theorem roAnchor : RoSlice 0x27e60 Deployment.anchor :=
  roField .anchor Deployment.anchorLength (fun _ => rfl) (by decide) (by decide +kernel)

theorem roBearer : RoSlice 0x277dd (Http.bearer ++ [0]) := by
  simp only [Http.bearer, List.append_assoc]
  refine roAppend (j := 0x27800) (roStatic (by decide +kernel)) ?_ (by decide)
  exact roAppend roAuthority (roStatic (n := 0x2780e) (by decide +kernel))
    (by rw [Deployment.hostLength])

end JobChannel.HTTPS.Agent.ServiceElf
