import Kernel.Proofs.VisitTxSendPrefix
import Kernel.Proofs.HighCopyRouteTxPlan
import Kernel.Proofs.EgressRunTemplate
import Kernel.Proofs.NetRunTxDecision
import Kernel.Proofs.HighCopyStackTxPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open Kernel.Proofs.Direct.SlotModel.NetRun.Send (Fits Caller)
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n h : Nat} {ip : Addr} {x y : View} {f : ByteArray}

theorem Dispatch.settings (d : Dispatch w e sig b j ip i a)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (online : ¬ offline (view a)) :
    EgressRun.Filter.Settings a.cpu.external (effectiveCfg pin w.deviceMac) := by
  have up := rxOnline (c := a) (.refl _) online
  have cpu := rxPrefixGuarded b ent.here.boot.1 d.path
  have dma : (traceWith e sig b (j+1)).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [ent.here.cfg]
    exact (entry ent.here.boot).dma
  have src := rxCallOnline call fun off => up (RunService.GuardedCpu.offlineSpan cpu dma off)
  obtain ⟨_,mac,cfg⟩ := ent.prior.2.online src
  apply (EgressRun.Filter.installed (cfg (.inl ent.src.user.cpu.ready.slot.user.cpl)) mac).frame
  refine d.frame.mono ?_
  intro q hq
  refine ⟨Workspace.input (.inl (by unfold Window at hq; omega)),?_⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  unfold Window at hq
  omega

structure Source (s : TraceStates) (j : Nat) (a c : PlatformState) (f : ByteArray) : Prop where
  call : EgressRun.Call c f
  caller : Caller (view a) (view c)
  len : (view a).regs[2].toNat = f.size
  size : (regRsi (s j).cpu).toNat = f.size
  mapped : ∀ t : Fin f.size, userMappedByte (s j).cpu.external
    ((regRdi (s j).cpu).toNat + t.val) f[t.val] 0

theorem Dispatch.source (d : Dispatch w e sig b j ip i a)
    (call : EgressRun.Call c f) (caller : Caller (view a) (view c))
    (staged : Direct.HighCopy.Staged a.cpu.external c.cpu.external 0 (view a).regs[6]
      0x1620000 (view a).regs[2].toNat) :
    Source (traceWith e sig b) j a c f := by
  obtain ⟨_,_,_,_,_,_,_,_,args,_⟩ := d.route
  have bx : (view c).regs[3].toNat = f.size := (congrArg BitVec.toNat call.saved).trans call.size
  have len : (view a).regs[2].toNat = f.size := by rw [← caller.bx,bx]
  refine ⟨call,caller,len,by rw [← args.second,len],?_⟩
  rw [← args.first]
  exact (d.memory.source staged).mapped (f := f) len.symm call.data

theorem Dispatch.copyResult (d : Dispatch w e sig b j ip i a)
    (result : TxPost w e sig b h [] a (view a) k c) :
    (∃ t, NetRun.Send.Exit (view a) 0xfffffffffffffff2 t ∧ Matches t (view c)) ∨
      ∃ f, Source (traceWith e sig b) j a c f := by
  obtain ⟨_,_,_,_,t,stop,mt,_⟩ := result.result
  cases stop with
  | failed _ _ _ out _ => exact .inl ⟨t,out,mt.direct⟩
  | copied _ _ _ arg bytes call _ =>
    exact .inr ⟨_,d.source call (arg.caller.matched mt.direct) bytes⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
