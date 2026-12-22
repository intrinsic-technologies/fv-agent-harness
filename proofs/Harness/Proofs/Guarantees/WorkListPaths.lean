import Harness.Proofs.Guarantees.WorkListSteps

set_option autoImplicit false
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body19ce body1e7f)
open Controller (word)
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline

structure Movement (P : CPU → CPU → Prop) : Prop where
  inside : ∀ {s t}, ToolsTrace.LocalPath body19ce s t → P s t
  join : ∀ {s t u}, P s t → P t u → P s u

def OnBatch (P : CPU → CPU → Prop) : Prop :=
  ∀ {s : CPU} {xs raw : Bytes} {names : List ResultIO.Entry},
    Binary.Site body19ce s 0x1abb → ToolsShared.Room s → Accum s xs →
    Records raw names → 0 < raw.length → raw.length ≤ 4096 →
    Resident s.external 0x100040350 raw →
    gpr s 3 = 0 → gpr s 12 = word raw.length →
    gpr s 13 = 0x10000c000 → gpr s 15 = 0x100040350 →
    ∃ t, P s t ∧ Binary.Site body19ce t 0x1a70 ∧
        Accum t (xs ++ names.flatMap ResultIO.listEntry) ∧
        Changed s.external t.external (libraryWrites s) ∧ Keep s t [0,1,2,3,6,7,8,9,10,11]

def OnDenied (P : CPU → CPU → Prop) : Prop :=
  ∀ {s : CPU} {path : Bytes},
    Binary.Site body1e7f s 0x1ec2 → ToolsShared.Room s → 0x103ef0120 ≤ (stackPtr s).toNat →
    Accum s [] → ToolsArgs.CStringAt s 0x10002c0d0 path → path.length ≤ 299 →
    ∃ t, P s t ∧ ErrorReturn s t 0x2085 (ResultIO.failure "open" path (gpr s 14).toInt)

def OnFailed (P : CPU → CPU → Prop) : Prop :=
  ∀ {s : CPU} {xs path : Bytes},
    Binary.Site body19ce s 0x1af0 → ToolsShared.Room s → 0x103ef0120 ≤ (stackPtr s).toNat →
    Accum s xs → ToolsArgs.CStringAt s 0x10002c0d0 path → path.length ≤ 299 →
    ∃ t, P s t ∧ ErrorReturn s t 0x1aff (xs ++ ResultIO.failure "getdents64" path (gpr s 12).toInt)

def OnClosed (P : CPU → CPU → Prop) : Prop :=
  ∀ {s : CPU} {xs : Bytes} {ok : Bool},
    Binary.Site body19ce s 0x1b19 → ToolsShared.Room s → StackRoom s →
    gpr s 5 = stackPtr s + 0xc0 →
    memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64 = (if ok then 1 else 0) →
    (if ok then Accum s xs else Assembled s xs) →
    ∃ t, P s t ∧ Output s t (ok, if ok && xs.isEmpty then literal "(empty directory)" else xs)

theorem movement : Movement Route where
  inside h := .ofLocal h
  join h g := h.join g

theorem onDenied (h : Denied) : OnDenied Route := by
  intro s path site room low buf src len
  obtain ⟨t,out⟩ := h site room low buf src len
  exact ⟨t,out.route,out⟩

theorem onFailed (h : Failed) : OnFailed Route := by
  intro s xs path site room low buf src len
  obtain ⟨t,out⟩ := h site room low buf src len
  exact ⟨t,out.route,out⟩

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
