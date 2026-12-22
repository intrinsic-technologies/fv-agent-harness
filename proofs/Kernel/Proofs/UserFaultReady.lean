import Kernel.Proofs.UserStateAccess
import Kernel.Proofs.UserFaultTables
import Kernel.Proofs.UserRunBacking
import Kernel.Proofs.RunNmiAccess
import Kernel.Proofs.UserInstrReplay
import X86Proofs.Step.MemoryModel

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open UserInstr (ReadSet StackSupport Controls Post ramCpu)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

structure Ready (inst : Bindings) (i : Fin 16) (s : BusCpu) : Prop where
  access : RunNmi.Access inst s
  root : s.CR3 = c6iMetalLayout.slotPml4 i
  tables : DescriptorRead.Tables s
  more : Installed s.external.ram
  back : UserRun.TrapBacked s.external.ram
  user : s.CPL = 3
  active : s.Thread_Status = .THREAD_ACTIVE
  vm : s.VMX_Operation_Mode = .Outside_VMX_Operation
  stack : s.SS.is_stack = some true
  descriptor : s.SS.descriptor_valid = some true
  cs : s.CS.is_stack = some false
  code : s.CS.is_code = some true
  data : s.CS.is_64bit_mode_data_segment = some false

variable {i : Fin 16} {s t : BusCpu} {p : Addr}

theorem read_visible (h : RunNmi.Visible i p) : ReadSet i p := by
  have page (hp : UserState.PageReads i p) : ReadSet i p := by
    refine .inr (.inl ⟨hp.1,?_⟩)
    rintro ⟨j,ne,hj⟩
    exact hp.2 j ne hj
  rcases h with h | h | h
  · exact page (.shared i h)
  · exact page (.slot h)
  · exact .inr (.inr h)

theorem visible_protected (h : RunNmi.Visible i p) : UserState.Protected p := by
  rcases h with h | h | h
  · exact .inl h.area
  · exact .inl (UserState.PageReads.slot h).1
  · change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at h
    exact .inr ⟨h.1,Nat.lt_of_lt_of_le h.2 (by decide)⟩

theorem post_visible (post : Post i (ramCpu s) t) :
    Frame (RunNmi.Visible i) s.external.ram t.external.ram := by
  apply post.frame.mono
  intro p hp
  have safe := (visible_protected hp).off_write i
  rintro (h | ⟨_,h⟩)
  · exact safe (.inl h)
  · exact safe (.inr (.inl h))

namespace Ready

variable [inst : Bindings]

theorem ofHardware (h : UserState.Hardware inst i s) (more : Installed s.external.ram)
    (back : UserRun.TrapBacked s.external.ram) (active : s.Thread_Status = .THREAD_ACTIVE)
    (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation) (stack : s.SS.is_stack = some true)
    (descriptor : s.SS.descriptor_valid = some true) (cs : s.CS.is_stack = some false)
    (code : s.CS.is_code = some true) (data : s.CS.is_64bit_mode_data_segment = some false) :
    Ready inst i s :=
  ⟨⟨h.machine,h.flat,by rw [h.cpl]; decide,h.debug,h.focus.boot,
    .inr ⟨i,h.root,h.focus.supervisor⟩⟩,h.root,h.tables,more,back,h.cpl,active,vm,
    stack,descriptor,cs,code,data⟩

theorem transfer (h : Ready inst i s) (regs : SystemRegistersEq (ramCpu s) (ramCpu t))
    (ctrl : Controls s t) (f : Frame (RunNmi.Visible i) s.external.ram t.external.ram)
    (flat : FlatCode64 t.CS) (user : t.CPL = 3) (active : t.Thread_Status = .THREAD_ACTIVE)
    (stack : t.SS.is_stack = some true) (descriptor : t.SS.descriptor_valid = some true)
    (cs : t.CS.is_stack = some false) (code : t.CS.is_code = some true)
    (data : t.CS.is_64bit_mode_data_segment = some false) : Ready inst i t := by
  unfold SystemRegistersEq at regs
  dsimp only [ramCpu] at regs
  obtain ⟨cr0,cr3,cr4,_,ef,_,_,_,gd,id,tr,ld,dr⟩ := regs
  have hc := h.access.machine
  have machine : Walk.Machine inst t :=
    ⟨⟨cr0.trans hc.cr0,ctrl.pat.trans hc.pat,ctrl.deft.trans hc.deft,
      ctrl.fixed.trans hc.fixed,ctrl.base.trans hc.base,ctrl.mask.trans hc.mask⟩,
      hc.env,cr4.trans hc.cr4,by rw [ef]; exact hc.nxe,
      by rw [ef]; exact hc.lme,by rw [ef]; exact hc.lma,by rw [cr3]; exact hc.cr3⟩
  have other := h.access.other h.root t.external f
  have table := f.mono (Q := (DescriptorTables c6iMetalLayout).contains) (fun _ hp => .inr (.inr hp))
  refine ⟨⟨machine,flat,by rw [user]; decide,dr.trans h.access.debug,other.boot,?_⟩,
    cr3.trans h.root,⟨gd.trans h.tables.gdtr,id.trans h.tables.idtr,tr.trans h.tables.tr,
      by rw [ld]; exact h.tables.ldtr,h.tables.installed.descriptor_frame table⟩,
    h.more.frame table,fun p hp => ctrl.backed p (h.back p hp),user,active,ctrl.vmx.trans h.vm,
    stack,descriptor,cs,code,data⟩
  rw [cr3]
  exact other.root

theorem after_fault (h : Ready inst i s) (post : Post i (ramCpu s) t) (ctrl : Controls s t)
    (flat : FlatCode64 t.CS) (user : t.CPL = 3) (active : t.Thread_Status = .THREAD_ACTIVE)
    (stack : t.SS.is_stack = some true) (descriptor : t.SS.descriptor_valid = some true)
    (cs : t.CS.is_stack = some false) (code : t.CS.is_code = some true)
    (data : t.CS.is_64bit_mode_data_segment = some false) : Ready inst i t :=
  h.transfer post.system ctrl (post_visible post) flat user active stack descriptor cs code data

theorem fetched (h : Ready inst i s) (n : Nat) (ip : Addr) :
    Ready inst i {afterFetches s n with Next_IP := ip} :=
  h.transfer ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ a => a,fun a => a⟩ (Frame.refl _)
    h.access.flat h.user h.active h.stack h.descriptor h.cs h.code h.data

theorem perturb (h : Ready inst i s) (st : UInt8) (m : Ram) (es : List (String × String))
    (agree : AgreeOn (ReadSet i) m s.external.ram) (support : StackSupport s.external.ram m) :
    Ready inst i (UserInstr.perturb s st m es) := by
  have f : Frame (RunNmi.Visible i) s.external.ram m := fun p hp => agree p (read_visible hp)
  have a := h.access.other h.root {s.external with ram := m,status := st} f
  have table : Frame (DescriptorTables c6iMetalLayout).contains s.external.ram m :=
    f.mono (fun _ hp => .inr (.inr hp))
  exact ⟨a.same rfl rfl,h.root,⟨h.tables.gdtr,h.tables.idtr,h.tables.tr,h.tables.ldtr,
    h.tables.installed.descriptor_frame table⟩,h.more.frame table,
    fun p hp => support p hp (h.back p hp),h.user,h.active,h.vm,h.stack,h.descriptor,
    h.cs,h.code,h.data⟩

end Ready

end Kernel.Proofs.Direct.UserFault
