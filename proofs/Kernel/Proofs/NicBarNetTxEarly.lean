import Kernel.Proofs.NetRunTxStatus
import Kernel.Proofs.SysTransitionStack

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell)
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall txStack eio)
open Kernel.Proofs.Direct.SlotModel.NetRun.Send (Fits Exit)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : TraceStates} {j : Nat} {ip : Addr} {x y z t : View} {m : Ram}

theorem words_past (h : ∀ k, k < 22 → WordAt m (cell (procTF 0) k) (trapWord x.regs k))
    (a v : Addr) (lo : 0x1200000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    ∀ k, k < 22 → WordAt (memStore m a v) (cell (procTF 0) k) (trapWord x.regs k) := by
  intro k hk
  apply (h k hk).past
  have tf : (procTF 0).toNat = 0x20d410 := by simpa using procTF_nat 0
  have ck : (cell (procTF 0) k).toNat = (procTF 0).toNat + 8*k := addr_sum _ _ (by omega)
  unfold Separate
  omega

theorem ret_past (h : WordAt m 0x123ff48 0x2070b2) (a v : Addr)
    (lo : 0x1200000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ff48) :
    WordAt (memStore m a v) 0x123ff48 0x2070b2 := by
  apply h.past
  unfold Separate
  simp only [BitVec.reduceToNat]
  omega

theorem state_past (h : memLoad m 0x20d4c0 32 = 1) (a v : Addr)
    (lo : 0x1200000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    memLoad (memStore m a v) 0x20d4c0 32 = 1 := by
  rw [read_past _ _ _ _ _ ?_]
  · exact h
  unfold Separate
  simp only [BitVec.reduceToNat]
  omega

structure TxKept (x : View) (m : Ram) : Prop where
  words : ∀ k, k < 22 → WordAt m (cell (procTF 0) k) (trapWord x.regs k)
  ret : WordAt m 0x123ff48 0x2070b2
  state : memLoad m 0x20d4c0 32 = 1

theorem TxKept.store (h : TxKept x m) (a v : Addr) (lo : 0x1200000 ≤ a.toNat)
    (hi : a.toNat + 8 ≤ 0x123ff48) : TxKept x (memStore m a v) :=
  ⟨words_past h.words a v lo (by omega),ret_past h.ret a v lo hi,state_past h.state a v lo (by omega)⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
