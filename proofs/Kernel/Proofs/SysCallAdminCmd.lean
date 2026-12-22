import Kernel.Proofs.SysCallAdminFrames
import Kernel.Proofs.NetRunDestroyWire
import Kernel.Proofs.NetRunDestroyCall
import Kernel.Proofs.PrepParamsFrame
import Kernel.Proofs.SysCallAdminOpen

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NicAdmin.Submit (Start patch preserved patch_frame patch_owner)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : DestroyCommand} {x y z : View} {h : Nat}

def cmdOf (c : DestroyCommand) : ByteArray :=
  ⟨Array.ofFn fun i : Fin 64 => Kernel.Proofs.Direct.NetRun.Destroy.initialByte c i.val⟩

theorem tab_get {n i : Nat} (f : Fin n → UInt8) (hi : i < n) :
    (ByteArray.mk (Array.ofFn f))[i]! = f ⟨i,hi⟩ := by
  have atI : i < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact hi
  rw [getElem!_pos (ByteArray.mk (Array.ofFn f)) i atI]
  exact Array.getElem_ofFn atI

theorem tab_get' {n i : Nat} (f : Fin n → UInt8) (a : ByteArray)
    (ha : a = ByteArray.mk (Array.ofFn f)) (hi : i < n) : a[i]! = f ⟨i,hi⟩ := by
  subst ha
  exact tab_get f hi

theorem cmdOf_get {i : Nat} (hi : i < 64) :
    (cmdOf c)[i]! = Kernel.Proofs.Direct.NetRun.Destroy.initialByte c i :=
  tab_get' (fun i : Fin 64 => Kernel.Proofs.Direct.NetRun.Destroy.initialByte c i.val) (cmdOf c) rfl hi

theorem startByte (call : Destroy.AtAdmin c 0x123fe90 x y)
    (st : Start 0x123fe48 0x123fe90 h y z) (j : Nat) (lo : 2 ≤ j) (n3 : j ≠ 3) (hi : j < 64) :
    peek z.ram (0x123fe90 + BitVec.ofNat 64 j) = some (Kernel.Proofs.Direct.NetRun.Destroy.initialByte c j) := by
  have lit : (0x123fe90 : Addr).toNat = 0x123fe90 := rfl
  have at' : ((0x123fe90 : Addr) + BitVec.ofNat 64 j).toNat = 0x123fe90 + j :=
    addr_sum _ j (by omega)
  have three : ((0x123fe90 : Addr) + 3).toNat = 0x123fe93 := by decide
  rw [st.ram]
  have pres : preserved 0x123fe90 (0x123fe90 + BitVec.ofNat 64 j) :=
    ⟨fun w => by unfold Window at w; omega,
      fun eq => n3 (by have := congrArg BitVec.toNat eq; omega)⟩
  refine (patch_frame cmdWs h _ _ pres).trans ?_
  refine (spillFrame y _ (fun w => by unfold Window at w; omega)).trans ?_
  exact call.command j hi

theorem startOwner (call : Destroy.AtAdmin c 0x123fe90 x y)
    (st : Start 0x123fe48 0x123fe90 h y z) :
    memLoad z.ram (0x123fe90+3) 8 = (Kernel.Proofs.Direct.NetRun.Destroy.initialByte c 3 ||| 1).toBitVec := by
  rw [st.ram,patch_owner]
  have pk : peek (Direct.EntryRestore.Nic.Wait.spill 0x123fe48 y) (0x123fe90+3) =
      some (Kernel.Proofs.Direct.NetRun.Destroy.initialByte c 3) :=
    (spillFrame y _ (fun w => by unfold Window at w; simp at w)).trans
      (call.command 3 (by decide))
  rw [PrepParams.byte_load pk,UInt8.toBitVec_or]
  rfl

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
