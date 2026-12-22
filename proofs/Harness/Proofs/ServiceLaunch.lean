import Harness.Proofs.ServiceLaunchChecks
import Harness.Proofs.ServiceLaunchErase

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Launch
open Kernel.Spec.Elf Kernel.Spec.PacketFilter Kernel.Spec.Guarantees.Definitions

def reserved (p : ByteArray) := check (fun i => baByte p (1+i) == 0) (baByte p 0 == 1) 1055
def networkPage (p : ByteArray) :=
  check (fun i => baByte p (1062+i) == 0) (reserved p) 3034
def accepted (p : ByteArray) := networkPage p && macOK p

theorem accepted_eq {p : ByteArray} (h : p.size = 4096) : accepted p = Page.network p := by
  rw [accepted,mac_eq,Page.network]
  apply congrArg (fun q => q && (Page.card p).isValidUnicast)
  apply Bool.eq_iff_iff.mpr
  simp only [networkPage,reserved,check_true,beq_iff_eq,decide_eq_true_eq,tail_all,layout_iff h]

def keyFlag (file : ByteArray) := check (fun i => tokenTest (baByte file i)) true

theorem keyFlag_eq (file : ByteArray) :
    keyFlag file file.size =
      (List.range file.size).all (fun i => Page.tokenByte (baByte file i)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [keyFlag,check_true,true_and,tokenTest_eq,List.all_eq_true,List.mem_range]
  rfl

def enabled (p file : ByteArray) : Bool :=
  accepted p && (decide (1 ≤ file.size ∧ file.size ≤ 1024) && keyFlag file file.size)

def result (p file : ByteArray) : Option Page.Launch :=
  if enabled p file then some (Page.fields file (Page.card p)) else none

theorem result_eq {p file : ByteArray} (h : p.size = 4096) :
    result p file = Page.parse p file := by
  rw [result,enabled,accepted_eq h,keyFlag_eq,Page.parse,Page.validToken]

theorem enabled_eq {p file : ByteArray} (h : p.size = 4096) :
    enabled p file = (Page.parse p file).isSome := by
  rw [← result_eq h,result]
  cases enabled p file <;> rfl

end JobChannel.HTTPS.Agent.ServiceElf.Launch
