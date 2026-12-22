import Kernel.Proofs.HighCopyIngressNetRxFilterCall
import Kernel.Proofs.HighCopyIngressNetRxSpill
import Kernel.Proofs.SysTransitionDelivery

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (Spilled CheckedRange FilterStart spillFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {j k l h : Nat} {ip : Addr} {x y z : View}
  {pkt : RxCompletion} {live : List RxCompletion} {regs : Runtime.Array 32 Addr}

abbrev RxConfig := Window 0x62a9c0 22

theorem rxConfigInput (p : Addr) (hp : RxConfig p) : Direct.Inputs p := by
  unfold RxConfig Window at hp
  exact SlotModel.Workspace.input (.inl (by omega))

variable [Kernel.Proofs.NetworkConfig]

theorem rxEntryConfig (ent : AtDispatchEntry w e sig b j 0 ip k a)
    (fresh : Fresh 0 (view a) y) (hd : SysTransition.Handler y 35 0x200cae x)
    (mt : Matches x (view c)) :
    Frame RxConfig (traceWith e sig b j).cpu.external c.cpu.external := by
  have push : x.ram = memStore y.ram 0x123ff10 y.regs[5] := by
    rw [hd.mem,SysTransition.pushed,fresh.spAt]
    rfl
  have pre : Frame RxConfig (traceWith e sig b j).cpu.external y.ram := by
    refine (ent.frame.mono rxConfigInput).trans (fresh.frame.mono ?_)
    intro p hp
    unfold RxConfig Window at hp
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  refine Frame.trans (m' := x.ram) ?_ (mt.mem.mono rxConfigInput)
  rw [push]
  refine Frame.afterWrite _ _ _ pre (by decide) ?_
  intro p hp lo _
  unfold RxConfig Window at hp
  change 0x123ff10 ≤ p.toNat at lo
  omega

theorem rxConfigInstalled
    (template : EgressRun.Filter.Template (traceWith e sig b j).cpu.external)
    (adopt : Direct.EgressRun.Adopted w e sig b j)
    (fr : Frame RxConfig (traceWith e sig b j).cpu.external d.cpu.external) :
    Direct.IngressFilter.Installed d.cpu.external (effectiveCfg pin w.deviceMac) :=
  ((EgressRun.Filter.installed template adopt).frame fr).ingress

end Kernel.Proofs.Direct.SlotModel.NetRow
