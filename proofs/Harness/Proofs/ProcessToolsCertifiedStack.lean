import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessToolsStackSites
import Harness.Proofs.ProcessToolsOperands
import Harness.Proofs.ProcessSlotStack
import Harness.Proofs.ProcessSlotCall

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Execution
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Spec.Runtime
open Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private def saveOK : ToolOperand → Bool
  | .save => true
  | _ => false

private def takeOK : ToolOperand → Bool
  | .take => true
  | _ => false

private theorem save_eq {o : ToolOperand} : saveOK o = true → o = .save := by
  cases o <;> simp [saveOK]

private theorem take_eq {o : ToolOperand} : takeOK o = true → o = .take := by
  cases o <;> simp [takeOK]

private theorem saveWritable {i : Nat} {s : CPU} (h : saveOK (operandAt i) = true)
    (access : Access i s) : DataWritable s (pushAddr s) 8 := by
  rw [Access, save_eq h] at access
  exact AccessibleBytes.write access

private theorem takeReadable {i : Nat} {s : CPU} (h : takeOK (operandAt i) = true)
    (access : Access i s) : DataReadable s (stackPtr s) 8 := by
  rw [Access, take_eq h] at access
  exact AccessibleBytes.read access

private def checkStackEntry (i : Nat) : StackOp → Bool
  | .push _ => saveOK (operandAt i)
  | .pop _ => takeOK (operandAt i)
  | .call disp => saveOK (operandAt i) &&
      decide ((branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling)
  | .ret => false

private theorem stackEntry_cert {i : Nat} {op : StackOp} (site : StackSite i op)
    (ok : checkStackEntry i op = true) : CertAt i := by
  cases op with
  | push src =>
    apply CertAt.of (forms := stackForm) stackTransport
    intro _ s _ access
    letI : Bindings := Slot3.profile
    refine ⟨(liveIn i).getLsbD, ⟨?_, rfl⟩, site.keep⟩
    rw [site.raw]
    change StackForm s (encodePushR64 src)
    have w := saveWritable (i := i) ok access
    rcases encodePushR64_spec src with ⟨op, eq, hop, _⟩ | ⟨rex, op, eq, hr, hop, _⟩
    · rw [eq]
      exact .push op hop w
    · rw [eq]
      exact .pushRex rex op hr hop w
  | pop dst =>
    apply CertAt.of (forms := stackForm) stackTransport
    intro _ s _ access
    letI : Bindings := Slot3.profile
    refine ⟨(liveIn i).getLsbD, ⟨?_, rfl⟩, site.keep⟩
    rw [site.raw]
    change StackForm s (encodePopR64 dst)
    have r := takeReadable (i := i) ok access
    rcases encodePopR64_spec dst with ⟨op, eq, hop, _⟩ | ⟨rex, op, eq, hr, hop, _⟩
    · rw [eq]
      exact .pop op hop r
    · rw [eq]
      exact .popRex rex op hr hop r
  | call disp =>
    simp only [checkStackEntry, Bool.and_eq_true, decide_eq_true_eq] at ok
    apply CertAt.of (forms := callForm) callTransport
    intro _ s ip access
    letI : Bindings := Slot3.profile
    have pre : DataPushPre s.RIP s := ⟨rfl, saveWritable ok.1 access⟩
    refine ⟨(liveIn i).getLsbD, ⟨rfl, Or.inl ⟨disp, site.raw, ?_, pre⟩⟩, site.keep⟩
    rw [ip]
    exact ok.2
  | ret => simp [checkStackEntry] at ok

def fixedStackEntries : List (Nat × StackOp) :=
  ToolsTrace.callSites ++ (ToolsTrace.pushSites ++ ToolsTrace.popSites)

theorem fixedStackEntries_cert {i : Nat} {op : StackOp}
    (h : (i, op) ∈ fixedStackEntries) : CertAt i := by
  have checked : fixedStackEntries.all (fun x => checkStackEntry x.1 x.2) = true := by
    kernel_rfl
  refine stackEntry_cert (i := i) (op := op) ?_ (List.all_eq_true.mp checked (i, op) h)
  unfold fixedStackEntries at h
  rcases List.mem_append.mp h with h | h
  · exact ToolsTrace.call_site h
  rcases List.mem_append.mp h with h | h
  · exact ToolsTrace.push_site h
  · exact ToolsTrace.pop_site h

def fixedStackOffsets : List Nat := fixedStackEntries.map Prod.fst

theorem fixedStackOffsets_cert {i : Nat} (h : i ∈ fixedStackOffsets) : CertAt i := by
  unfold fixedStackOffsets at h
  obtain ⟨⟨j, op⟩, mem, eq⟩ := List.mem_map.mp h
  subst eq
  exact fixedStackEntries_cert mem

end JobChannel.HTTPS.Agent.ProcessTools.Certified
