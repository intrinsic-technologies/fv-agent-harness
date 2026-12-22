import Kernel.Proofs.FlowCertQueueWire
import Kernel.Proofs.World

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Proofs.Checked.Ena NicAdmin
open scoped Service
openEnaInternals

variable {cfg : Ena.Config} {m : Ram}

def txCq : IoQueue := {cqBase := 0x1603000, depth := 256}
def rxCq : IoQueue := {cqBase := 0x1605000, depth := 256, cqId := 1}
def txSq : IoQueue := {txCq with sqBase := some 0x1604000}
def rxSq : IoQueue := {rxCq with sqBase := some 0x1606000}

def txCqReady (d : Ena.Device) :=
  {d with tx := some txCq, ctrl := {d.ctrl with
    txCompleted := 0, txCqBase := 0x1603000, txDepth := 256,
    txSqDestroyed := false, txCqDestroyed := false}}
def txSqReady (d : Ena.Device) :=
  {d with tx := some txSq, ctrl := {d.ctrl with txSqDestroyed := false}}
def rxCqReady (d : Ena.Device) := {d with rx := some rxCq}
def rxSqReady (d : Ena.Device) := {d with rx := some rxSq}

def cqBody (s : Kernel.Proofs.Checked.Ena.Step cfg m) (out id : Nat) :=
  putField (putField (putField s (out + 20) 4 0x71c) (out + 8) 2 id) (out + 10) 2 256

def sqBody (s : Kernel.Proofs.Checked.Ena.Step cfg m) (out db : Nat) :=
  putField (putField s (out + 8) 2 0) (out + 12) 4 db

theorem txCqCommand (s : Kernel.Proofs.Checked.Ena.Step cfg m) (_dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (_head : s.nic.adminHead = 5) (_ready : s.nic.resetFinished = true)
    (_ok : s.nic.ctrl.failed = false) (prior : s.nic.tx = none)
    (idle : s.nic.ctrl.txPending = []) (host : s.nic.ctrl.hostSet = true)
    (rx : s.nic.rx = none) (extra : s.nic.ctrl.extraCqs = []) (out : Nat) :
    adminCommand s (wire 5 txCqBytes) out =
      (cqBody {s with nic := txCqReady s.nic} out 0, 0) := by
  obtain ⟨_,_,op,flags,words,depth,_⟩ := txCqFields
  have free : nextFreeCqId s.nic = some 0 := by
    rw [nextFreeCqId,usedCqIds,prior,rx,extra]
    rfl
  simp only [adminCommand,op,createCq,queue,free,Id.run,pure,
    host,flags,words,depth,txCqBase,txCqReady,prior,idle,
    ringShape]
  rfl

theorem txSqCommand (s : Kernel.Proofs.Checked.Ena.Step cfg m) (_dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (_head : s.nic.adminHead = 6) (_ready : s.nic.resetFinished = true)
    (_ok : s.nic.ctrl.failed = false) (prior : s.nic.tx = some txCq)
    (host : s.nic.ctrl.hostSet = true) (out : Nat) :
    adminCommand s (wire 6 txSqBytes) out =
      (sqBody {s with nic := txSqReady s.nic} out 0x1040, 0) := by
  obtain ⟨_,_,op,dir,p1,p2,index,depth⟩ := txSqFields
  simp only [adminCommand,op,createSq,queue,Id.run,pure,
    host,dir,p1,p2,index,depth,txSqBase,txSqReady,prior,
    ringShape]
  rfl

theorem rxCqCommand (s : Kernel.Proofs.Checked.Ena.Step cfg m) (_dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (_head : s.nic.adminHead = 7) (_ready : s.nic.resetFinished = true)
    (_ok : s.nic.ctrl.failed = false) (prior : s.nic.rx = none)
    (host : s.nic.ctrl.hostSet = true) (tx : s.nic.tx = some txSq)
    (extra : s.nic.ctrl.extraCqs = []) (out : Nat) :
    adminCommand s (wire 7 rxCqBytes) out =
      (cqBody {s with nic := rxCqReady s.nic} out 1, 0) := by
  obtain ⟨_,_,op,flags,words,depth,_⟩ := rxCqFields
  have free : nextFreeCqId s.nic = some 1 := by
    rw [nextFreeCqId,usedCqIds,prior,tx,extra]
    rfl
  simp only [adminCommand,op,createCq,queue,free,Id.run,pure,
    host,flags,words,depth,rxCqBase,prior,
    ringShape]
  rfl

theorem rxSqCommand (s : Kernel.Proofs.Checked.Ena.Step cfg m) (_dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (_head : s.nic.adminHead = 8) (_ready : s.nic.resetFinished = true)
    (_ok : s.nic.ctrl.failed = false) (prior : s.nic.rx = some rxCq)
    (host : s.nic.ctrl.hostSet = true) (out : Nat) :
    adminCommand s (wire 8 rxSqBytes) out =
      (sqBody {s with nic := rxSqReady s.nic} out 0x1044, 0) := by
  obtain ⟨_,_,op,dir,p1,p2,index,depth⟩ := rxSqFields
  simp only [adminCommand,op,createSq,queue,Id.run,pure,
    host,dir,p1,p2,index,depth,rxSqBase,prior,
    ringShape]
  rfl

end Kernel.Proofs.Direct.FlowCert
