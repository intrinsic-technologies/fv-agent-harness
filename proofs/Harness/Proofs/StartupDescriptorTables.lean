import Harness.Proofs.StartupNicCalls
import Harness.Spec.Agent.Handoff

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.PacketFilter
open _root_.JobChannel.Harness.Isolation

theorem ring_eq (i : Fin 4) :
    ring i = Guarantees.Transport.pipeAddr KernelLinkMap.pinned i.val := by
  change BitVec.ofNat 64 (0x212960 + i.val * 4120) = BitVec.ofNat 64 (0x212960 + 4120 * i.val)
  rw [Nat.mul_comm i.val]

theorem fileAddr_eq (i : Fin 8) :
    BitVec.ofNat 64 (0x211d60 + i.val * 24) =
      Guarantees.Transport.openFileAddr KernelLinkMap.pinned i.val := by
  change BitVec.ofNat 64 (0x211d60 + i.val * 24) = BitVec.ofNat 64 (0x211d60 + 24 * i.val)
  rw [Nat.mul_comm i.val]

private theorem table_entry (idx : Nat) (lt : idx ≤ 8) :
    let d := (if idx = 0 then 0 else (0x20000 + idx).toUInt32 : UInt32)
    resolve (d.toNat % 65536) ((d.toNat / 65536) % 256) =
      resolve idx (if idx = 0 then 0 else 2) := by
  have finite : ∀ j : Fin 9,
      let d := (if j.val = 0 then 0 else (0x20000 + j.val).toUInt32 : UInt32)
      resolve (d.toNat % 65536) ((d.toNat / 65536) % 256) =
        resolve j.val (if j.val = 0 then 0 else 2) := by decide
  exact finite ⟨idx,by omega⟩

variable {m : Ram} {w : InitialWorld}

theorem open_of_tables (booted : Roles.tables w m) : Open m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,procs,desc,queue,objects⟩ := booted
  constructor
  · intro i fd
    have row := desc i fd
    change number m i fd = _ at row
    simp only [descriptor] at row
    have lt : fdAt i.val fd.val ≤ 8 := by unfold fdAt; split <;> decide
    rw [handle,row,table_entry _ lt]
    exact resolve_boot _ _
  · intro i
    have row := objects ⟨i.val,by omega⟩
    dsimp only at row
    rw [ite_eq_left i.isLt] at row
    obtain ⟨a,b,c,d,_⟩ := row
    simp only [file,fileAddr_eq i,a,b,c,d,fileAt,ite_eq_left i.isLt]
    have convert : ∀ j : Fin 8,
        (3+j.val%2).toUInt32.toNat = 3+j.val%2 ∧ (j.val/2).toUInt32.toNat = j.val/2 ∧
        (j.val%2).toUInt32.toNat = j.val%2 := by decide
    rw [(convert i).1,(convert i).2.1,(convert i).2.2]
    rfl
  · intro i
    have row := queue ⟨i.val,by omega⟩
    dsimp only at row
    rw [ite_eq_left i.isLt] at row
    rw [ring_eq]
    exact row
  · intro i
    have p := procs i
    split at p
    · rw [ite_eq_left (by assumption)]
      exact p.1
    · rw [ite_eq_right (by assumption)]
      exact p.1
  · intro i
    have p := procs i
    split at p
    · exact p.2.2.2.2.1
    · rw [ite_eq_right (by omega)]
      exact p.2
  · intro i h
    have p := procs i
    rw [ite_eq_left h] at p
    exact ⟨p.2.2.2.2.2.1,p.2.2.2.2.2.2.1⟩

theorem atFirst {r : Harness.Spec.Runtime.Run large} {k : Nat} {out : NicResult} (h : First cuts r k out) :
    Open (r.state k).cpu.external := by
  have role : roles r k out := h.2.2
  exact open_of_tables role.2.2.2.2.1

end JobChannel.HTTPS.Agent
