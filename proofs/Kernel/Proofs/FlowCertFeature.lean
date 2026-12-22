import Kernel.Proofs.FlowCertAdminBytes
import Kernel.Proofs.ServiceOpen
import X86Proofs.Step.Memory

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Proofs.Checked.Ena NicAdmin
open scoped Service
openEnaInternals

def featureByte (op id : BitVec 8) (a b : BitVec 32) (i : Nat) : UInt8 :=
  if 24 ≤ i ∧ i < 28 then storedByte b (i-24)
  else if 20 ≤ i ∧ i < 24 then storedByte a (i-20)
  else if 17 ≤ i ∧ i < 18 then storedByte id (i-17)
  else if 2 ≤ i ∧ i < 3 then storedByte op (i-2)
  else 0

def featureBytes (op id : BitVec 8) (a b : BitVec 32) :=
  tabulateBytes 64 (featureByte op id a b)

def getGroupsBytes := featureBytes 8 26 0 0
def setGroupsBytes := featureBytes 9 26 0 0x1f
def setMtuBytes := featureBytes 9 14 1500 0
def disableBytes := featureBytes 9 26 0 0

variable {cfg : Ena.Config} {m : Ram}

theorem getGroupsFields :
    field (wire 2 getGroupsBytes) 0 2 = 2 ∧ field (wire 2 getGroupsBytes) 3 1 = 1 ∧
    field (wire 2 getGroupsBytes) 2 1 = 8 ∧ field (wire 2 getGroupsBytes) 16 1 = 0 ∧
    field (wire 2 getGroupsBytes) 17 1 = 26 ∧ field (wire 2 getGroupsBytes) 18 2 = 0 ∧
    field (wire 2 getGroupsBytes) 20 4 = 0 ∧ field (wire 2 getGroupsBytes) 24 4 = 0 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,getGroupsBytes,featureBytes,tabulateGet]
  decide +kernel

theorem setGroupsFields :
    field (wire 3 setGroupsBytes) 0 2 = 3 ∧ field (wire 3 setGroupsBytes) 3 1 = 1 ∧
    field (wire 3 setGroupsBytes) 2 1 = 9 ∧ field (wire 3 setGroupsBytes) 16 1 = 0 ∧
    field (wire 3 setGroupsBytes) 17 1 = 26 ∧ field (wire 3 setGroupsBytes) 18 2 = 0 ∧
    field (wire 3 setGroupsBytes) 20 4 = 0 ∧ field (wire 3 setGroupsBytes) 24 4 = 31 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,setGroupsBytes,featureBytes,tabulateGet]
  decide +kernel

theorem setMtuFields :
    field (wire 4 setMtuBytes) 0 2 = 4 ∧ field (wire 4 setMtuBytes) 3 1 = 1 ∧
    field (wire 4 setMtuBytes) 2 1 = 9 ∧ field (wire 4 setMtuBytes) 16 1 = 0 ∧
    field (wire 4 setMtuBytes) 17 1 = 14 ∧ field (wire 4 setMtuBytes) 18 2 = 0 ∧
    field (wire 4 setMtuBytes) 20 4 = 1500 ∧ field (wire 4 setMtuBytes) 24 4 = 0 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,setMtuBytes,featureBytes,tabulateGet]
  decide +kernel

theorem disableFields :
    field (wire 10 disableBytes) 0 2 = 10 ∧ field (wire 10 disableBytes) 3 1 = 1 ∧
    field (wire 10 disableBytes) 2 1 = 9 ∧ field (wire 10 disableBytes) 16 1 = 0 ∧
    field (wire 10 disableBytes) 17 1 = 26 ∧ field (wire 10 disableBytes) 18 2 = 0 ∧
    field (wire 10 disableBytes) 20 4 = 0 ∧ field (wire 10 disableBytes) 24 4 = 0 := by
  simp (disch := decide) only [field,wire,wire_get,wireByte,disableBytes,featureBytes,tabulateGet]
  decide +kernel

theorem getGroupsCommand (s : Kernel.Proofs.Checked.Ena.Step cfg m) (_head : s.nic.adminHead = 2)
    (_ready : s.nic.resetFinished = true) (_ok : s.nic.ctrl.failed = false)
    (groups : s.nic.ctrl.groups = 0xff) (out : Nat) :
    adminCommand s (wire 2 getGroupsBytes) out =
      (putField (putField s (out + 8) 4 0xff) (out + 12) 4 0xff, 0) := by
  obtain ⟨_,_,op,res,feature,tail,_,_⟩ := getGroupsFields
  simp only [adminCommand,op,res,feature,tail,groups]
  rfl

theorem setGroupsCommand (s : Kernel.Proofs.Checked.Ena.Step cfg m) (_head : s.nic.adminHead = 3)
    (_ready : s.nic.resetFinished = true) (_ok : s.nic.ctrl.failed = false) (out : Nat) :
    adminCommand s (wire 3 setGroupsBytes) out =
      (withCtrl s {s.nic.ctrl with aenqConfigured := true, groups := 0x1f, disabled := false}, 0) := by
  obtain ⟨_,_,op,res,feature,tail,a,b⟩ := setGroupsFields
  simp only [adminCommand,op,res,feature,tail,a,b]
  rfl

theorem setMtuCommand (s : Kernel.Proofs.Checked.Ena.Step cfg m) (_head : s.nic.adminHead = 4)
    (_ready : s.nic.resetFinished = true) (_ok : s.nic.ctrl.failed = false)
    (_credit : s.nic.ctrl.credits = 16) (out : Nat) :
    adminCommand s (wire 4 setMtuBytes) out =
      (withCtrl s {s.nic.ctrl with mtu := 1500}, 0) := by
  obtain ⟨_,_,op,res,feature,tail,a,_⟩ := setMtuFields
  simp only [adminCommand,op,res,feature,tail,a]
  rfl

theorem disableCommand (s : Kernel.Proofs.Checked.Ena.Step cfg m) (_head : s.nic.adminHead = 10)
    (_ready : s.nic.resetFinished = true) (_ok : s.nic.ctrl.failed = false)
    (_posted : s.nic.rx.map (·.posted) = some 32) (out : Nat) :
    adminCommand s (wire 10 disableBytes) out =
      (withCtrl s {s.nic.ctrl with aenqConfigured := true, groups := 0, disabled := true}, 0) := by
  obtain ⟨_,_,op,res,feature,tail,a,b⟩ := disableFields
  simp only [adminCommand,op,res,feature,tail,a,b]
  rfl

end Kernel.Proofs.Direct.FlowCert
