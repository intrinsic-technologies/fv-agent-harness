import Kernel.Proofs.DmaRunCapture
import Kernel.Proofs.DmaRunDataWrites
import Kernel.Proofs.EgressRunPostedTx
import Kernel.Proofs.RxPostSelect
import Kernel.Proofs.Direct

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
openEnaInternals

def RxSqLayout (d : Ena.Device) : Prop :=
  ∀ q base, d.rx = some q → q.sqBase = some base → base = enaRxSqBase ∧ q.depth = 256

def AqLayout (cfg : Ena.Config) (m : Ram) : Prop :=
  regWord cfg m Reg.aqBase 8 = enaAqBase ∧ regWord cfg m Reg.aqCaps 4 % 65536 = 32

structure ServiceInputs (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input) : Prop where
  sq : ∀ ev ∈ barEvents cfg m, ev.offset = Reg.rxSqDb → RxSqLayout d
  aq : let s := DmaRun.captureStep cfg d m
       s.nic.ctrl.adminTail.isSome → i.adminReady → AqLayout cfg s.ram
  pending : DmaRun.RxCqTarget (serviceControl (DmaRun.captureStep cfg d m) i).nic
  tx : let s := prepareService cfg d m i (barEvents cfg m)
       i.txFetchReady → EgressRun.ReadsTx cfg s.nic s.ram
  targets : RxPost.Targets cfg (applyBar0Writes cfg d m i).nic

def InputRule : Prop :=
  ∀ {w e sig b k t}, Booted pin w e b → CoveredPrefix e sig b k →
    BusStep e (steppedWith e sig b k) t →
    let x := steppedWith e sig b k
    ServiceInputs x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)

end Kernel.Proofs.Direct.RunIngress
