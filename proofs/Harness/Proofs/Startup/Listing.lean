import Harness.Proofs.Startup.Sites

set_option autoImplicit false
namespace JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs Kernel.Spec.Elf

structure Encoding where
  start : Nat
  raw : List UInt8

inductive Row where
  | ordinary (e : Encoding)
  | syscall (n : Nat)
  | ud2 (n : Nat)
  | int3 (n : Nat)

def Row.encoding : Row → Encoding
  | .ordinary e => e
  | .syscall n => ⟨n,[0x0f,0x05]⟩
  | .ud2 n => ⟨n,[0x0f,0x0b]⟩
  | .int3 n => ⟨n,[0xcc]⟩

def Row.site : Row → Option Encoding
  | .ordinary e => some e
  | _ => none

def Row.special (r : Row) :=
  r.encoding.raw = [0x0f,0x05] ∨ r.encoding.raw = [0x0f,0x0b] ∨ r.encoding.raw = [0xcc]

def Encoding.stop (e : Encoding) := e.start + e.raw.length
def Encoding.contains (e : Encoding) (i : Nat) := e.start ≤ i ∧ i < e.stop
def Encoding.matches (e : Encoding) (img : ByteArray) :=
  0 < e.raw.length ∧ e.raw.length ≤ 15 ∧ Slice img e.start e.raw

instance (e : Encoding) (img : ByteArray) : Decidable (e.matches img) := by
  unfold Encoding.matches
  infer_instance

def scan (img : ByteArray) : Nat → List Row → Bool
  | start, [] => decide (start = fileSize img)
  | start, r :: rs =>
    decide (r.encoding.start = start ∧ r.encoding.matches img) &&
    scan img r.encoding.stop rs

variable {img : ByteArray} {start i : Nat} {rows : List Row} {r : Row}

theorem aligned (ok : scan img start rows = true) (mem : r ∈ rows) :
    start ≤ r.encoding.start ∧ r.encoding.matches img := by
  induction rows generalizing start with
  | nil => contradiction
  | cons y ys ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨Nat.le_of_eq ok.1.1.symm,ok.1.2⟩
    · obtain ⟨bound,bytes⟩ := ih ok.2 tail
      rw [← ok.1.1]
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) bound,bytes⟩

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

def Site.encoding (s : Site σ) : Encoding := ⟨s.start,s.raw⟩

def Site.atImage (s : Site σ) (img : ByteArray) :=
  ∀ cpu, Mapped img cpu → ReadyToStep cpu → s.pre cpu →
    ∃ t, stepTo cpu t ∧ ReadyToStep t ∧ (s.eff cpu).Holds cpu t

structure Table (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] where
  rows : List Row
  sites : List (Site σ)
  linked : sites.map Site.encoding = rows.filterMap Row.site

structure Complete (t : Table σ) (img : ByteArray) : Prop where
  executable : ∀ s ∈ t.sites, s.encoding.matches img ∧ s.atImage img
  covering : ∀ i, i < fileSize img →
    ∃ row ∈ t.rows, row.encoding.contains i ∧ row.encoding.matches img ∧
      (∀ other ∈ t.rows, other.encoding.contains i → other = row) ∧
      ((∃ s ∈ t.sites, s.encoding = row.encoding ∧ s.atImage img) ∨ row.special)

end JobChannel.Startup
