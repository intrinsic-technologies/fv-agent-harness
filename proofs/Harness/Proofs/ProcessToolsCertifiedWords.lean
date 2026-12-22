import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessToolsOperands
import Harness.Proofs.ProcessSlotWord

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

theorem CertAt.wordLoad {i : Nat} {dst : BitVec 4} {am : AddrMode}
    (h : (i, ToolsTrace.Move.load dst am) ∈ ToolsTrace.loadSites) : CertAt i := by
  have site := ToolsTrace.load_site h
  obtain ⟨hr, _, hx, hb⟩ := am.rexByte_true_spec dst
  apply CertAt.of (forms := movLoadForm) movLoadTransport
  intro _ s ip access
  exact ⟨(liveIn i).getLsbD, ⟨am.rexByte true dst, regLow dst, am, hr,
    site.valid, hx, hb, site.raw, ToolsTrace.loadPre h ip access, fun _ bit => bit⟩, site.keep⟩

theorem CertAt.wordStore {i : Nat} {src : BitVec 4} {am : AddrMode}
    (h : (i, ToolsTrace.Move.store src am) ∈ ToolsTrace.storeSites) : CertAt i := by
  have site := ToolsTrace.store_site h
  obtain ⟨hr, _, hx, hb⟩ := am.rexByte_true_spec src
  apply CertAt.of (forms := movStoreForm) movStoreTransport
  intro _ s ip access
  exact ⟨(liveIn i).getLsbD, ⟨am.rexByte true src, regLow src, am, hr,
    site.valid, hx, hb, site.raw, ToolsTrace.storePre h ip access, fun _ bit => bit⟩, site.keep⟩

private def isLoad : ToolsTrace.Move → Bool
  | .load _ _ => true
  | _ => false

private def isStore : ToolsTrace.Move → Bool
  | .store _ _ => true
  | _ => false

def wordOffsets : List Nat := (ToolsTrace.loadSites ++ ToolsTrace.storeSites).map Prod.fst

theorem wordOffsets_cert {i : Nat} (h : i ∈ wordOffsets) : CertAt i := by
  unfold wordOffsets at h
  obtain ⟨⟨j, op⟩, mem, eq⟩ := List.mem_map.mp h
  subst eq
  rcases List.mem_append.mp mem with hload | hstore
  · have checked : ToolsTrace.loadSites.all (fun x => isLoad x.2) = true := by kernel_rfl
    have ok : isLoad op = true := List.all_eq_true.mp checked _ hload
    cases op with
    | load dst am => exact CertAt.wordLoad hload
    | _ => simp [isLoad] at ok
  · have checked : ToolsTrace.storeSites.all (fun x => isStore x.2) = true := by kernel_rfl
    have ok : isStore op = true := List.all_eq_true.mp checked _ hstore
    cases op with
    | store src am => exact CertAt.wordStore hstore
    | _ => simp [isStore] at ok

end JobChannel.HTTPS.Agent.ProcessTools.Certified
