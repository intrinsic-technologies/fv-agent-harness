import Kernel.Proofs.ProcessForkEarly
import Kernel.Proofs.ProcessForkReturn
import Kernel.Proofs.FamilyForkLocalChosen
import Kernel.Proofs.FamilyForkTameEndpoint

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open SlotModel (Selected DataKept)
open SlotModel.ProcessRun (ForkReturn forkStack CopySource ForkResources)
open SlotModel.ProcessRun.Family (FStep ForkWithTrapWords PrepP ForkPoint StageReply
  ForkReply SuccessTameTick CopyTameTick)
open SlotModel.SysTransition (PidStep AtDispatchEntry ForkNM trapWord)
open Direct.Schedule (procTF cell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def ForkEntryAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (ip : Addr) : Resume.Post := fun h x =>
  (∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j p ip k a ∧ Span e sig (FStep w e sig) k a h x) ∧
  ForkWithTrapWords w e sig b j p h x

def ForkExhaustedAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (ip : Addr) : Resume.Post := fun t d =>
  ∃ h x, ForkEntryAt w e sig b j p ip h x ∧ Span e sig (FStep w e sig) h x t d ∧
    Selected w e p d ∧ SlotModel.Kept x d ∧ DataKept x d ∧ d.cpu.MXCSR = x.cpu.MXCSR ∧
    ∃ z, ForkReturn (view x).regs (forkStack (view x).regs x.cpu.external)
      0xfffffffffffffff5 z ∧ Matches z (view d)

structure ForkCopyFrom (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (ip : Addr) (h : Nat) (x : PlatformState)
    (c : Fin 16) (l : Nat) (f : PlatformState) : Prop where
  entry : ForkEntryAt w e sig b j p ip h x
  route : ∃ k a, Span e sig (FStep w e sig) h x k a ∧ Span e sig (PrepP w e sig p) k a l f
  frame : Frame (ForkNM p) (traceWith e sig b j).cpu.external f.cpu.external
  diff : p ≠ c
  big : 3 ≤ c.val
  free : memLoad x.cpu.external (fieldAddr c 688) 32 = 0
  selected : Selected w e p f
  kept : SlotModel.Kept x f
  data : DataKept x f
  mx : f.cpu.MXCSR = x.cpu.MXCSR
  dma : FlowCert.DmaBacked f.cpu.external
  mem : restricted w f.cpu.external
  copy : CopySource (view x).regs p c (view f)
  resources : ForkResources p f.cpu.external
  words : ∀ i, i < 22 → WordAt f.cpu.external (cell (procTF p) i)
    (trapWord (view (traceWith e sig b (j+1))).regs i)

def ForkCopyAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (ip : Addr) : Resume.Post := fun t d =>
  ∃ h x c l f, ForkCopyFrom w e sig b j p ip h x c l f ∧
    l < t ∧ restricted w d.cpu.external ∧ SlotModel.Kept f d ∧ DataKept f d ∧
    ∃ z, ForkPoint w e z d ∧
      ((Direct.UserImage.acceptable (SlotModel.ProcessRun.copyRam f.cpu.external) p c ∧
        Span e sig (SuccessTameTick w e sig b p c (NetRun.pidCounter f)) l f t d ∧
        StageReply (view x).regs p c (view f) z) ∨
      (¬ Direct.UserImage.acceptable (SlotModel.ProcessRun.copyRam f.cpu.external) p c ∧
        Span e sig (CopyTameTick w e sig b p c) l f t d ∧
        ForkReply (view x).regs p c (view f) z))

def ForkAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (ip : Addr) : Resume.Post := fun t d =>
  ForkRefusedAt w e sig b j p ip 0xffffffffffffffff t d ∨
  ForkRefusedAt w e sig b j p ip 0xfffffffffffffff5 t d ∨
  ForkExhaustedAt w e sig b j p ip t d ∨ ForkCopyAt w e sig b j p ip t d

theorem ForkAt.status {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b d : PlatformState} {j t : Nat} {p : Fin 16} {ip : Addr}
    (out : ForkAt w e sig b j p ip t d) : d.cpu.CPL = 0 ∧ d.cpu.RIP = 0x200cae := by
  rcases out with no | full | ex | copy
  · exact ⟨no.result.1,no.result.2.1⟩
  · exact ⟨full.result.1,full.result.2.1⟩
  · obtain ⟨_,_,_,_,sel,_,_,_,_,ret,mt⟩ := ex
    exact ⟨sel.ready.core.priv,mt.pc.trans ret.pc⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,point,result⟩ := copy
    refine ⟨point.ready.toReady.core.priv,point.same.direct.pc.trans ?_⟩
    rcases result with ⟨ok,_,post⟩ | ⟨_,_,post⟩
    · exact (post.reply ok).returned.1
    · exact post.returned.1

end Kernel.Proofs.Direct.ProcessFiles
