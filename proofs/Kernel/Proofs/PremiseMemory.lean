import Kernel.Proofs.PremiseWorld
import Kernel.Proofs.PremiseEnv
import Kernel.Proofs.LoaderSpanMemory
import Kernel.Proofs.Chunks
import Kernel.Spec.Guarantees.PremiseChecks

noncomputable section

namespace Kernel.Proofs.Premise
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform Kernel.Spec.GrubBoot
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def base (k : Nat) : Addr := BitVec.ofNat 64 (0x100000 + 4096*k)

def loader : Loader where
  info := base 0
  map := base 1
  cmd := base 2
  mods := base 3
  sources := [base 4, base 5, base 6, base 7]
  command := seedCmdToken env
  entries := c6iMetalE820

private def header (i : Nat) : Nat :=
  match i with
  | 0 => 0x4c
  | 4 => loader.cmd.toNat
  | 5 => (Loader.modules world).length
  | 6 => loader.mods.toNat
  | 11 => loader.entries.length * 24
  | 12 => loader.map.toNat
  | _ => 0

private def mapByte (off : Nat) : UInt8 :=
  let e := loader.entries.getD (off / 24) (⟨0,0⟩,0)
  let i := off % 24
  if i < 4 then (20 >>> (8*i) : Nat).toUInt8
  else if i < 12 then (e.1.base.toNat >>> (8*(i-4))).toUInt8
  else if i < 20 then (e.1.size >>> (8*(i-12))).toUInt8
  else (e.2.toNat >>> (8*(i-20))).toUInt8

private def descriptorByte (off : Nat) : UInt8 :=
  let i := off / 16
  let a := (loader.sources.getD i 0).toNat
  let n := ((Loader.modules world).getD i ByteArray.empty).size
  let word := if off % 16 < 4 then a else if off % 16 < 8 then a+n else 0
  (word >>> (8*(off%4))).toUInt8

def page (k i : Nat) : UInt8 :=
  match k with
  | 0 => (header (i/4) >>> (8*(i%4))).toUInt8
  | 1 => mapByte i
  | 2 => baByte (loader.command.push 0) i
  | 3 => descriptorByte i
  | k+4 => baByte ((Loader.modules world).getD k ByteArray.empty) i

def content (i : Nat) : UInt8 := page (i / 4096) (i % 4096)

def region : PhysRange := ⟨0x100000,0x100000⟩

def Present (m : Ram) : Prop :=
  ∀ p, region.contains p → peek m p = some (content (p.toNat - 0x100000))

def raw : Ram :=
  put (put {} 0x100000000 0x3f00000000 (fun _ => 0)) 0x100000 0x3ff00000 content

private theorem raw_low (p : Addr) (hp : 0x100000 ≤ p.toNat ∧ p.toNat < 0x40000000) :
    peek raw p = some (content (p.toNat - 0x100000)) := by
  unfold raw
  rw [peek_put _ _ _ _ _ (by decide), ite_eq_left hp]

theorem raw_present : Present raw := by
  intro p hp
  change 0x100000 ≤ p.toNat ∧ p.toNat < 0x200000 at hp
  exact raw_low p (by omega)

theorem raw_backed_low : Backed raw ⟨0x100000,0x3ff00000⟩ := by
  intro p hp
  change (peek raw p).isSome
  rw [raw_low p hp]
  rfl

theorem raw_backed_high : Backed raw ⟨0x100000000,0x3f00000000⟩ := by
  intro p hp
  change 0x100000000 ≤ p.toNat ∧ p.toNat < 0x4000000000 at hp
  change (peek raw p).isSome
  unfold raw
  rw [peek_put _ _ _ _ _ (by decide), ite_eq_right (by omega),
      peek_put _ _ _ _ _ (by decide), ite_eq_left hp]
  rfl

theorem raw_apertures : ∀ r ∈ apertures, ∀ p, r.contains p → peek raw p = none := by
  intro r hr p hp
  have outside : p.toNat ≥ 0x40000000 ∧
      (p.toNat < 0x100000000 ∨ p.toNat ≥ 0x4000000000) := by
    simp only [apertures, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [Kernel.Spec.Uart.page, PhysRange.contains, BitVec.toNat_ofNat] at hp <;> omega
  unfold raw
  rw [peek_put _ _ _ _ _ (by decide), ite_eq_right (by omega),
      peek_put _ _ _ _ _ (by decide), ite_eq_right (by omega)]
  change ({} : Ram)[p]? = none
  simp

namespace Present
variable {m : Ram}

theorem backed (h : Present m) {r : PhysRange}
    (lo : 0x100000 ≤ r.base.toNat) (hi : r.base.toNat + r.size ≤ 0x200000) : Backed m r := by
  intro p hp
  change (peek m p).isSome
  rw [h p (by
    change 0x100000 ≤ p.toNat ∧ p.toNat < 0x200000
    unfold PhysRange.contains at hp
    omega)]
  rfl

theorem byte (h : Present m) {k i : Nat} (hk : k < 8) (hi : i < 4096) :
    peek m (base k + BitVec.ofNat 64 i) = some (page k i) := by
  have b : (base k).toNat = 0x100000 + 4096*k := addr_nat (by omega)
  have a := addr_sum (base k) i (by omega)
  rw [h _ (by
    change 0x100000 ≤ _ ∧ _ < 0x200000
    omega), a, b, content]
  rw [show (0x100000 + 4096*k + i - 0x100000) / 4096 = k by omega,
      show (0x100000 + 4096*k + i - 0x100000) % 4096 = i by omega]

theorem dword (h : Present m) {k i : Nat} (hk : k < 8) (hi : i + 4 ≤ 4096) :
    ramReadU32 m (base k + BitVec.ofNat 64 i) = word4 (page k) i := by
  have atByte (j : Nat) (hj : j < 4) :
      ramReadByte m (base k + BitVec.ofNat 64 i + BitVec.ofNat 64 j) = page k (i+j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    change (peek m _).getD 0 = _
    rw [h.byte hk (by omega)]
    rfl
  have b0 := atByte 0 (by decide)
  let a := base k + BitVec.ofNat 64 i
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at b0
  have b1 : ramReadByte m (a+1) = page k (i+1) := atByte 1 (by decide)
  have b2 : ramReadByte m (a+2) = page k (i+2) := atByte 2 (by decide)
  have b3 : ramReadByte m (a+3) = page k (i+3) := atByte 3 (by decide)
  unfold ramReadU32
  rw [b0, b1, b2, b3]
  rfl

theorem qword (h : Present m) {k i : Nat} (hk : k < 8) (hi : i + 8 ≤ 4096) :
    ramReadU64 m (base k + BitVec.ofNat 64 i) = word8 (fun j => page k (i+j)) := by
  apply read_word8_of_peek
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.byte hk (by omega)

theorem bytes (h : Present m) {k : Nat} {data : ByteArray} (hk : k < 8)
    (fit : data.size ≤ 4096) (image : page k = baByte data) :
    ramReadBytes m (base k) data.size = data := by
  apply LoaderSpan.Contents.read
  apply LoaderSpan.Contents.of_bytes
  · have b : (base k).toNat = 0x100000 + 4096*k := addr_nat (by omega)
    omega
  · intro i hi
    rw [h.byte hk (by omega), image, baByte, dite_eq_left hi]

end Present

end Kernel.Proofs.Premise
