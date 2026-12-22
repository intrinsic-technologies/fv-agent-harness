import Harness.Proofs.HighItemFrame
import Harness.Proofs.HighItemMoreOps
import Harness.Proofs.ProcessService.HighPartsSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {m : σ} {i j k pc : Nat} {x : Word}
  {bs xs ys : Bytes}

variable {seen : List Bytes}

variable {items : List Item}

open Transport (SafeReturn CertWalk CertCursor CertStep)
open Projection (Writes Inner)

variable {tab : Table} {f : Fields.Index}
variable {addr : Nat} {expected : Bytes}

def Rejected (s t : X86.State σ) (pc : Nat) :=
  InReply s t pc 0 ∧ dword t 15 = 0 ∧ dword t 0 = 0

variable [Separate σ] [StackModel σ]

theorem Parsed.callParts {mode : Bool} (p : Parsed s t m pc tab seen items f)
    (parts : Parts.HighParts) (w : Pushed t u 0x472c (pcAt j)) (step : CertStep t u)
    (target : (pcAt j).toNat < memoryLimit σ)
    (lt : i < tab.limit) (arg : dword t 7 = BitVec.ofNat 32 i)
    (name : Fields.CName addr expected) (loc : gpr t 6 = pcAt addr)
    (dst : gpr t 2 = if mode then frameAt s 480 else 0)
    (safe : SafeReturn (pcAt j) := by decide) :
    match Parts.parts tab mode expected i items with
    | none => ∃ b, Rejected s b j
    | some out => ∃ b, Parsed s b m j tab seen out f ∧ dword b 0 = 1 := by
  have inv := p.invoke p.ro w target
  have := p.args.depth
  have := p.args.localNat 480 (by decide)
  have := inv.spNat
  have := p.spNat
  have args : Parts.Args u s := ⟨inv.args,inv.constants,by omega,p.args,by omega⟩
  have away : TableAway (Spills t 1) := by unfold TableAway Spills; intros; omega
  have batch := p.batch.move p.args inv.diff away (by unfold BatchArea Spills; intros; omega)
  have addr : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [inv.sp,inv.slot]
  obtain ⟨v,r,walk⟩ := parts (mode := mode) (inv.site partsFound) args
    (p.table.move inv.diff away) lt (by rw [dword,inv.keep 7 (by decide)]; exact arg)
    name ((inv.keep 6 (by decide)).trans loc) ((inv.keep 2 (by decide)).trans dst) batch
    (by rw [addr]; exact safe)
  have cert := CertWalk.cons step walk
  have ch : ∀ {val}, Parts.Returned u v s val → Changed t.external v.external (Inner s) := by
    intro val ret
    exact (inv.diff.widen (by unfold Inner Spills; intros; omega)).trans
      (ret.delta.widen (by unfold Parts.writes Spills BatchArea Inner; intros; omega))
  cases e : Parts.parts tab mode expected i items with
  | none =>
    rw [e,Parts.Result] at r
    have ret := inv.back r.result
    exact ⟨v,⟨p.after ret (ch r) (by unfold Inner ReplyLocal; intros; omega),p.safe,p.cert.join cert⟩,
      by rw [dword,ret.saved 15 (by decide)]; exact p.zero,by rw [dword,ret.result]; rfl⟩
  | some out =>
    rw [e,Parts.Result] at r
    have ret := inv.back r.1.result
    exact ⟨v,p.batchChange ret (ch r.1) r.2 cert,by rw [dword,ret.result]; rfl⟩

theorem failItem (exit : HighEpilogue)
    (h : Rejected s t 0x3e36) : Reject s := by
  obtain ⟨b,hb,gb,fb⟩ := step3e36 (CertCursor.start (h.1.site moreFound))
  obtain ⟨u,hu,gu⟩ := step3e38 hb
  rw [fb,h.2.2,beq_self_eq_true] at hu
  exact rejectProjection exit (h.1.later hu (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb]))
    (by rw [dword,gu,gb]; exact h.2.1)

omit [StackModel σ] in
theorem passItem (p : At s t 0x3e36 tab seen items) (ch : Changed m t.external (Writes s))
    (good : (dword t 0 == 0) = false) : ItemResult s m tab (some (seen,items)) := by
  obtain ⟨b,hb,gb,fb⟩ := step3e36 (CertCursor.start (p.site moreFound))
  obtain ⟨u,hu,gu⟩ := step3e38 hb
  rw [fb,good] at hu
  have pu := p.later hu (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb])
  exact ⟨u,pu.forget,hu.mem.symm ▸ ch,pu.cert⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
