import Kernel.Proofs.PrepParamsDigits
import Kernel.Proofs.LoaderSpanLayout

namespace Kernel.Proofs.Direct.PrepParams
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {m : Ram} {l : Loader} {w : InitialWorld} {e : PlatformEnv}

def fileTag := "/boot/kernel.elf ".toUTF8.data.toList
def clockTag := "tsc_mhz=2900 ".toUTF8.data.toList
def timeTag := "epoch=".toUTF8.data.toList
def seedTag := "seed=".toUTF8.data.toList

inductive Timed (env : PlatformEnv) : List UInt8 → Prop
  | absent (zero : env.bootEpochSec = 0) : Timed env (seedCmdToken env).data.toList
  | present {xs : List UInt8} (digits : Decimal xs env.bootEpochSec.toNat) :
      Timed env (timeTag ++ xs ++ [32] ++ (seedCmdToken env).data.toList)

inductive Clocked (env : PlatformEnv) : List UInt8 → Prop
  | absent {xs} (tail : Timed env xs) : Clocked env xs
  | present {xs} (tail : Timed env xs) : Clocked env (clockTag ++ xs)

inductive Command (env : PlatformEnv) : List UInt8 → Prop
  | absent {xs} (tail : Clocked env xs) : Command env xs
  | present {xs} (tail : Clocked env xs) : Command env (fileTag ++ xs)

private theorem time_bytes (n : Nat) :
    (s!"epoch={n} ").toUTF8.data.toList = timeTag ++ n.repr.toUTF8.data.toList ++ [32] := by
  change ("epoch=".toUTF8 ++ n.repr.toUTF8 ++ " ".toUTF8).data.toList = _
  rw [ByteArray.toList_data_append, ByteArray.toList_data_append]
  rfl

theorem command (h : l.Valid w e m) : Command e l.command.data.toList := by
  obtain ⟨file,clock,time,hf,hc,ht,eq⟩ := h.commandLine.2.2.1
  have timed : Timed e (time.data.toList ++ (seedCmdToken e).data.toList) := by
    rcases ht with ht | ⟨z,ht⟩
    · rw [ht, time_bytes]
      exact .present (decimal_repr _ e.bootEpochSec.toNat_lt)
    · rw [ht]
      exact .absent z
  have clocked : Clocked e (clock.data.toList ++ (time.data.toList ++ (seedCmdToken e).data.toList)) := by
    rcases hc with hc | hc <;> rw [hc]
    · exact .absent timed
    · exact .present timed
  rw [eq]
  simp only [ByteArray.toList_data_append, List.append_assoc]
  rcases hf with hf | hf <;> rw [hf]
  · exact .absent clocked
  · exact .present clocked

theorem Timed.nonzero {xs} (h : Timed e xs) : 0 ∉ xs := by
  cases h with
  | absent => exact seed_nonzero e
  | present digits =>
    have tag : 0 ∉ timeTag := by decide +kernel
    simp [digits.nonzero, seed_nonzero e, tag]

theorem Clocked.nonzero {xs} (h : Clocked e xs) : 0 ∉ xs := by
  cases h with
  | absent tail => exact tail.nonzero
  | present tail =>
    have tag : 0 ∉ clockTag := by decide +kernel
    simp [tail.nonzero, tag]

theorem Command.nonzero {xs} (h : Command e xs) : 0 ∉ xs := by
  cases h with
  | absent tail => exact tail.nonzero
  | present tail =>
    have tag : 0 ∉ fileTag := by decide +kernel
    simp [tail.nonzero, tag]

theorem contents (h : l.Valid w e m) : LoaderSpan.Contents m l.cmd (l.command.push 0) := by
  obtain ⟨safe,backed⟩ := LoaderSpan.command_ok h
  have fits : l.cmd.toNat + 256 ≤ 2^64 := LoaderSpan.safe_fits safe
  have bound := h.commandLine.2.1
  apply LoaderSpan.Contents.of_read
  · rw [ByteArray.size_push]
    omega
  · rw [ByteArray.size_push]
    exact backed
  · rw [ByteArray.size_push]
    exact h.commandLine.2.2.2

theorem command_byte (h : l.Valid w e m) {i : Nat} (hi : i ≤ l.command.size) :
    peek m (l.cmd + BitVec.ofNat 64 i) = (l.command.data.toList ++ [0])[i]? := by
  have sz : i < (l.command.push 0).size := by rw [ByteArray.size_push]; omega
  have sz' : i < (l.command.push 0).data.toList.length := by rw [Array.length_toList]; exact sz
  rw [← Array.toList_push, ← ByteArray.data_push, List.getElem?_eq_getElem sz',
    Array.getElem_toList]
  exact (contents h).byte i sz

theorem command_char (h : l.Valid w e m) {i : Nat} (hi : i < l.command.size) :
    ∃ b : UInt8, peek m (l.cmd + BitVec.ofNat 64 i) = some b ∧ b ≠ 0 := by
  have sz : i < l.command.data.toList.length := by rw [Array.length_toList]; exact hi
  rw [command_byte h (Nat.le_of_lt hi), List.getElem?_append_left sz, List.getElem?_eq_getElem sz]
  refine ⟨_,rfl,?_⟩
  intro zero
  exact (command h).nonzero (zero ▸ List.getElem_mem sz)

theorem command_end (h : l.Valid w e m) :
    peek m (l.cmd + BitVec.ofNat 64 l.command.size) = some 0 := by
  rw [command_byte h (Nat.le_refl _), List.getElem?_append_right
    (by rw [Array.length_toList]; exact Nat.le_refl _), Array.length_toList]
  change ([0] : List UInt8)[l.command.size - l.command.size]? = some 0
  rw [Nat.sub_self]
  rfl

end Kernel.Proofs.Direct.PrepParams
