import Kernel.Proofs.UserAccessPhysical
import Kernel.Proofs.UserInstrReplay

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {i : Fin 16} {ops : Stores} {a : Addr}

theorem storeBytes_cons (x : Addr × UInt8) (xs : Stores) (b : Uart.Bus) :
    storeBytes (x::xs) b = storeBytes xs (PhysicalMemory.write b x.1 x.2) := rfl

theorem sameByte (ops : Stores) {b c : Uart.Bus} (h : peek b.ram a = peek c.ram a) :
    peek (storeBytes ops b).ram a = peek (storeBytes ops c).ram a := by
  induction ops generalizing b c with
  | nil => exact h
  | cons x xs ih =>
    rw [storeBytes_cons,storeBytes_cons]
    apply ih
    rw [(bus_put b x.1 x.2).1,(bus_put c x.1 x.2).1,peek_write,peek_write,h]

theorem Confined.tail {x : Addr × UInt8} (h : Confined i (x::ops)) : Confined i ops :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem Confined.frame (h : Confined i ops) (b : Uart.Bus) :
    Frame (fun p => ¬ (c6iMetalLayout.slotRange i).contains p) b.ram (storeBytes ops b).ram := by
  induction ops generalizing b with
  | nil => exact Frame.refl _
  | cons x xs ih =>
    rw [storeBytes_cons]
    refine Frame.trans ?_ (ih h.tail _)
    rw [(bus_put b x.1 x.2).1]
    exact Frame.write _ _ _ (fun hn => hn (h x (by simp)))

theorem Confined.logs (h : Confined i ops) (b : Uart.Bus) :
    (storeBytes ops b).writesRev = b.writesRev ∧
    (storeBytes ops b).status = b.status ∧
    (storeBytes ops b).storesRev = ops.reverse ++ b.storesRev := by
  induction ops generalizing b with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    have high := UserState.slot_high (s := i) (h x (by simp))
    have off : ¬ Uart.page.contains x.1 := by
      change ¬ (0xea600000 ≤ x.1.toNat ∧ x.1.toNat < 0xea601000)
      omega
    rw [storeBytes_cons]
    obtain ⟨uart,status,stores⟩ := ih h.tail (PhysicalMemory.write b x.1 x.2)
    obtain ⟨_,hs,hlog,hu⟩ := bus_put b x.1 x.2
    refine ⟨uart.trans (hu off),status.trans hs,?_⟩
    rw [stores,hlog,List.reverse_cons,List.append_assoc]
    rfl

theorem Confined.backed (h : Confined i ops) (b : Uart.Bus) (hb : UserRun.SlotBacked b.ram i) :
    UserRun.SlotBacked (storeBytes ops b).ram i := by
  induction ops generalizing b with
  | nil => exact hb
  | cons x xs ih =>
    rw [storeBytes_cons]
    exact ih h.tail _ (fun p hp => bus_grows _ _ _ p (hb p hp))

def afterStore (s : BusCpu) (ops : Stores) : BusCpu :=
  { dataAccess s "store" with external := storeBytes ops s.external }

theorem Confined.replay (h : Confined i ops) (s : BusCpu) (st : UInt8) (m : Ram)
    (es : List (String × String)) :
    UserInstr.ReplayWith es (afterStore s ops) (afterStore (UserInstr.perturb s st m es) ops)
      s.external.ram m := by
  let z := UserInstr.perturb s st m es
  obtain ⟨u,_,p⟩ := h.logs s.external
  obtain ⟨v,_,q⟩ := h.logs z.external
  exact ⟨rfl,rfl,u.trans v.symm,p.trans q.symm,
    fun _ eq => sameByte ops (b := s.external) (c := z.external) eq⟩

end Kernel.Proofs.Direct.UserAccess
