import Kernel.Proofs.FlowCertTransportEarlyMixed
import Kernel.Proofs.NicExecDirectionProbe

namespace Kernel.Proofs.Direct.NetRun.Early.ProbeSetup
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Registry NicAdmin NicAdmin.Probe
open LoaderBoundary.Direction (Marked)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

variable {x : View} {n : Nat} {Q : View → Prop} {pc : Addr} {op : Form}

theorem atSite {S : Addr → Form → Prop} (site : PC.Site S pc op)
    (no : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc) : Site S pc op :=
  ⟨site.original,site.skip,no⟩

theorem readId {d : BitVec 32} (site : Site (Marked Direct.Site) pc (FsRecovery.Form16.read16 0 (.rip d)))
    (next : Addr) (addr : pc + 7 + d.signExtend 64 = 0x62a9e2#64) (succ : pc + 7 = next)
    (ip : x.pc = pc)
    (cont : GuardPath n ⟨next,x.put 0 ((memLoad x.ram 0x62a9e2#64 16).setWidth 64),
      x.flags,x.ram⟩ Q) : GuardPath (n+1) x Q := by
  refine .noStore site ip ?_ (fun _ => rfl) fun _ => ?_
  · change Inside Direct.Inputs (x.pc + 7 + d.signExtend 64) 2
    rw [ip,addr]
    exact sequence_inside.mono fun _ h => .inl h
  · change GuardPath n ⟨x.pc+7,x.put 0
      ((memLoad x.ram (x.pc+7+d.signExtend 64) 16).setWidth 64),x.flags,x.ram⟩ Q
    rw [ip,addr,succ]
    exact cont

theorem writeId (site : Site (Marked Direct.Site) pc op) (next : Addr) (tag : Nat) (lt : tag < 32)
    (guard : ∀ y : View, y.pc = pc → op.guard y)
    (eff : ∀ (y : View) (s : Sample), y.pc = pc → op.eval y s =
      ⟨next,y.regs,y.flags,.store 0x62a9e2#64 (y.regs[tag].setWidth 16)⟩)
    (ip : x.pc = pc)
    (cont : GuardPath n ⟨next,x.regs,x.flags,memStore x.ram 0x62a9e2#64
      (x.regs[tag].setWidth 16)⟩ Q) : GuardPath (n+1) x Q := by
  refine GuardPath.issue (.inl ⟨site,fun s => ?_⟩) ip (guard x ip) fun s => ?_
  · rw [eff x s ip]
    exact Journal.store (by decide) (by decide) (by unfold BudgetSep; decide)
  · rw [eff x s ip]
    exact cont

theorem writeMarker (site : Site (Marked FlowCert.DmaSite) pc (dma16 2 (.abs none 0 0x1600000)))
    (next : Addr) (succ : pc+8 = next) (ip : x.pc = pc)
    (cont : GuardPath n ⟨next,x.regs,x.flags,memStore x.ram 0x1600000#64
      (x.regs[2].setWidth 16)⟩ Q) : GuardPath (n+1) x Q := by
  refine GuardPath.issue (.inr site) ip marker_inside fun _ => ?_
  change GuardPath n ⟨x.pc+8,x.regs,x.flags,memStore x.ram 0x1600000#64
      (x.regs[2].setWidth 16)⟩ Q
  rw [ip,succ]
  exact cont

theorem addOffset {v : BitVec 32} (site : Site (Marked Direct.Site) pc (PrepPci.orImm32 0xc9 v))
    (next : Addr) (succ : pc + 6 = next) (ip : x.pc = pc)
    (cont : ∀ f, GuardPath n ⟨next,x.put 1 (((x.regs[1].setWidth 32) ||| v).setWidth 64),
      f,x.ram⟩ Q) : GuardPath (n+1) x Q := by
  apply GuardPath.atPc ip
  refine GuardPath.noStore site rfl ?_ (fun _ => rfl) (fun _ => ?_)
  all_goals try direct_regs [PrepPci.orImm32]
  rw [show pc + 6#64 = next from succ]
  exact cont _

theorem beforeCaps (ip : x.pc = 0x208cce) :
    GuardPath 6 x (BeforeMarker (requestCaps x.ram) 0x208cec 15 x) := by
  refine readId (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip208cce (by decide))
    0x208cd5 (by decide) (by decide) ip ?_
  refine GuardPath.noStore (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip208cd5 (by decide))
    rfl ?_ (fun _ => rfl) (fun _ => ?_)
  all_goals try direct_regs [PrepMap.lea32X,leaSpec]
  refine writeId (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip208cd9 (by decide))
    0x208ce1 15 (by decide) ?_ ?_ rfl ?_
  · intro y h
    direct_regs [store16X,NetRun.dma16X,h]
    exact sequence_inside
  · intro y s h
    direct_regs [store16X,NetRun.dma16X,h]
  refine GuardPath.noStore (atSite LoaderBoundary.Direction.Checked.EntryRestore.Nic.ip208ce1 (by decide))
    rfl ?_ (fun _ => rfl) (fun _ => ?_)
  all_goals try direct_regs [ProcRecovery.movzx16X]
  refine GuardPath.noStore (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip208ce5 (by decide))
    rfl ?_ (fun _ => rfl) (fun _ => ?_)
  all_goals try direct_normalize
  refine GuardPath.noStore (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip208cea (by decide))
    rfl ?_ (fun _ => rfl) (fun _ => ?_)
  all_goals try direct_regs [PrepMap.sub32,Form.sub_value]
  apply GuardPath.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [requestCaps,nextId,show (15 : Fin 32).val = 15 by rfl,increment]
  · simp [requestCaps,nextId,increment]
  · simp [requestCaps,nextId,complement]
  · intro j hj ne
    change j ∉ [0,1,2,15] at ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2.1,Ne.symm ne.2.2.2]
  · simp [requestCaps,nextId,increment]

theorem markCaps {y : View}
    (h : BeforeMarker (requestCaps x.ram) 0x208cec 15 x y) :
    GuardPath 2 y (Prepared (requestCaps x.ram) 0x208cfa 15 x) := by
  refine writeMarker (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip208cec (by decide))
    0x208cf4 (by decide) h.pc ?_
  refine addOffset (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip208cf4 (by decide))
    0x208cfa (by decide) rfl fun _ => ?_
  simp only [View.put,index_val,BitVec.reduceToNat]
  apply GuardPath.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simpa [show (15 : Fin 32).val = 15 by rfl] using h.id
  · simpa using offset_encoded (q := requestCaps x.ram) h.ecx (caps_offset rfl)
  · intro j hj ne
    have hreg := h.regs j hj ne
    change j ∉ [0,1,2,15] at ne
    simp at ne
    simp [Ne.symm ne.2.1,hreg]
  · simp only [h.ram,h.dx,marked]

theorem setupCaps (ip : x.pc = 0x208cce) :
    GuardPath 8 x (Prepared (requestCaps x.ram) 0x208cfa 15 x) := by
  exact (beforeCaps ip).bind (fun _ h => markCaps h)

theorem beforeStatus (r : ResetPhase) (ip : x.pc = 0x209c60) :
    GuardPath 6 x (BeforeMarker (requestStatus r x.ram) 0x209c7b 3 x) := by
  refine readId (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip209c60 (by decide))
    0x209c67 (by decide) (by decide) ip ?_
  refine GuardPath.noStore (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip209c67 (by decide))
    rfl ?_ (fun _ => rfl) (fun _ => ?_)
  all_goals try direct_regs [PrepMap.lea32,leaSpec]
  refine writeId (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip209c6a (by decide))
    0x209c71 3 (by decide) ?_ ?_ rfl ?_
  · intro y h
    direct_regs [NicBar.store16,h]
    exact sequence_inside
  · intro y s h
    direct_regs [NicBar.store16,h]
  refine GuardPath.noStore (atSite LoaderBoundary.Direction.Checked.EntryRestore.Nic.ip209c71 (by decide))
    rfl ?_ (fun _ => rfl) (fun _ => ?_)
  all_goals try direct_regs [ProcRecovery.movzx16]
  refine GuardPath.noStore (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip209c74 (by decide))
    rfl ?_ (fun _ => rfl) (fun _ => ?_)
  all_goals try direct_normalize
  refine GuardPath.noStore (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip209c79 (by decide))
    rfl ?_ (fun _ => rfl) (fun _ => ?_)
  all_goals try direct_regs [PrepMap.sub32,Form.sub_value]
  apply GuardPath.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [requestStatus,nextId,show (3 : Fin 32).val = 3 by rfl,increment]
  · simp [requestStatus,nextId,increment]
  · simp [requestStatus,nextId,complement]
  · intro j hj ne
    change j ∉ [0,1,2,3] at ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2.1,Ne.symm ne.2.2.2]
  · simp [requestStatus,nextId,increment]

theorem markStatus {y : View} (r : ResetPhase)
    (h : BeforeMarker (requestStatus r x.ram) 0x209c7b 3 x y) :
    GuardPath 3 y (fun y => Prepared (requestStatus r x.ram) 0x209c8e 3 x y ∧
      y.regs[0] = 0xa800005c) := by
  refine writeMarker (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip209c7b (by decide))
    0x209c83 (by decide) h.pc ?_
  refine addOffset (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip209c83 (by decide))
    0x209c89 (by decide) rfl fun _ => ?_
  simp only [View.put,index_val,BitVec.reduceToNat]
  refine GuardPath.noStore (atSite LoaderBoundary.Direction.Checked.NicAdmin.Probe.ip209c89 (by decide))
    rfl ?_ (fun _ => rfl) (fun _ => ?_)
  all_goals try direct_normalize
  apply GuardPath.done
  refine ⟨⟨rfl,?_,?_,?_,?_⟩,by simp⟩
  · simpa [show (3 : Fin 32).val = 3 by rfl] using h.id
  · simpa using offset_encoded (q := requestStatus r x.ram) h.ecx (status_offset rfl)
  · intro j hj ne
    have hreg := h.regs j hj ne
    change j ∉ [0,1,2,3] at ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1,hreg]
  · simp only [h.ram,h.dx,marked]

theorem setupStatus (r : ResetPhase) (ip : x.pc = 0x209c60) :
    GuardPath 9 x (fun y => Prepared (requestStatus r x.ram) 0x209c8e 3 x y ∧
      y.regs[0] = 0xa800005c) := by
  exact (beforeStatus r ip).bind (fun _ h => markStatus r h)

end Kernel.Proofs.Direct.NetRun.Early.ProbeSetup
