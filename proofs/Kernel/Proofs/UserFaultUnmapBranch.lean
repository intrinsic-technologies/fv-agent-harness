import Kernel.Proofs.UserFaultUnmapSites
import Kernel.Proofs.ProcessRunSelect
import Kernel.Proofs.UserMapRunFlush

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ownsFp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {x y : View} {i : Fin 16}

def dropOwner (m : Ram) (i : Fin 16) :=
  if ownsFp m i then memStore m 0x20d1f8 0xffffffff#32 else m

def ownerCost (m : Ram) (i : Fin 16) : Nat := if ownsFp m i then 3 else 2

structure ComparedOwner (x : View) (i : Fin 16) (y : View) : Prop where
  pc : y.pc = if ownsFp x.ram i then 0x200fce else 0x200fd8
  regs : y.regs = x.regs
  ram : y.ram = x.ram

theorem compareOwner (pc : x.pc = 0x200fc5) (idx : x.regs[15].setWidth 32 = (bump i.val).setWidth 32) :
    Cert 2 x (ComparedOwner x i) := by
  apply Cert.atPc pc
  refine Cert.issue DwordCompare.ip200fc5 rfl ?_ fun _ => ?_
  · exact fpuOwner.mono fun _ hp => Workspace.input hp
  change Cert 1 ⟨0x200fcc,x.regs,(cmpSpec (memLoad x.ram 0x20d1f8 32)
    (x.regs[15].setWidth 32)).store x.flags,x.ram⟩ _
  refine Cert.jcc ip200fcc 0x200fd8 0x200fce (by decide) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  change (if condHolds 5 (StatusFlags.ofRFLAGS ((cmpSpec (memLoad x.ram 0x20d1f8 32)
    (x.regs[15].setWidth 32)).store x.flags)) then 0x200fd8 else 0x200fce) = _
  rw [StatusFlags.ofRFLAGS_store,neq_branch,idx]
  unfold ownsFp
  cases (memLoad x.ram 0x20d1f8 32 == (bump i.val).setWidth 32) <;> rfl

structure OwnerDropped (x : View) (i : Fin 16) (y : View) : Prop where
  pc : y.pc = 0x200fd8
  regs : y.regs = x.regs
  ram : y.ram = dropOwner x.ram i

theorem exit_fpu (pc : x.pc = 0x200fc5) (idx : x.regs[15].setWidth 32 = (bump i.val).setWidth 32) :
    Cert (ownerCost x.ram i) x (OwnerDropped x i) := by
  have cmp := compareOwner pc idx
  by_cases hit : ownsFp x.ram i = true
  · rw [ownerCost,ite_eq_left hit]
    refine cmp.bind (m := 1) ?_
    intro z h
    apply Cert.atPc (h.pc.trans (ite_eq_left hit))
    refine Cert.issue ip200fce rfl fpuOwner fun _ => .done ⟨rfl,h.regs,?_⟩
    change memStore z.ram 0x20d1f8 0xffffffff#32 = _
    rw [h.ram,dropOwner,ite_eq_left hit]
  · rw [ownerCost,ite_eq_right hit]
    exact cmp.weaken fun _ h => ⟨h.pc.trans (ite_eq_right hit),h.regs,
      h.ram.trans (show x.ram = dropOwner x.ram i by rw [dropOwner,ite_eq_right hit])⟩

structure ComparedSlot (x : View) (i : Fin 16) (y : View) : Prop where
  pc : y.pc = if Direct.UserMap.current x.ram i then 0x200fe1 else 0x200ff7
  regs : y.regs = x.regs
  ram : y.ram = x.ram

theorem exit_current (pc : x.pc = 0x200fd8) (idx : x.regs[15].setWidth 32 = (bump i.val).setWidth 32) :
    Cert 2 x (ComparedSlot x i) := by
  apply Cert.atPc pc
  refine Cert.issue DwordCompare.ip200fd8 rfl ?_ fun _ => ?_
  · exact currentSlot.mono fun _ hp => Workspace.input hp
  change Cert 1 ⟨0x200fdf,x.regs,(cmpSpec (memLoad x.ram 0x20d1f0 32)
    (x.regs[15].setWidth 32)).store x.flags,x.ram⟩ _
  refine Cert.jcc ip200fdf 0x200ff7 0x200fe1 (by decide) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  change (if condHolds 5 (StatusFlags.ofRFLAGS ((cmpSpec (memLoad x.ram 0x20d1f0 32)
    (x.regs[15].setWidth 32)).store x.flags)) then 0x200ff7 else 0x200fe1) = _
  rw [StatusFlags.ofRFLAGS_store,neq_branch,idx]
  unfold Direct.UserMap.current
  cases (memLoad x.ram 0x20d1f0 32 == (bump i.val).setWidth 32) <;> rfl

theorem exit_clear (pc : x.pc = 0x200fed) :
    Cert 1 x (fun y => y = ⟨0x200ff7,x.regs,x.flags,memStore x.ram 0x20d1f0 0xffffffff#32⟩) := by
  apply Cert.atPc pc
  exact .issue ip200fed rfl currentSlot fun _ => .done rfl

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
