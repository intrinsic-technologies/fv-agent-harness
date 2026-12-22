import Harness.Proofs.ServiceDecodeProjectStatusName
import Harness.Proofs.ServiceDecodeProjectKinds
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

namespace Projection

variable {tab : Table} {f : Fields.Index} {cnt : Nat} {total : BitVec 32}
variable {next : List Bytes} {out : List Item} {addr : Nat} {expected : Bytes}

def Rejected (s t : X86.State σ) (pc : Nat) :=
  InReply s t pc 0 ∧ dword t 15 = 0 ∧ dword t 0 = 0

theorem Parsed.batchChange (p : Parsed s t m pc tab seen items f)
    (r : After t u j x) (ch : Changed t.external u.external (Inner s)) (b : Batch s u.external out) :
    Parsed s u m j tab seen out f := by
  have := p.args.depth
  have := p.args.localNat 224 (by decide)
  exact p.resume (p.after r ch (by unfold Inner ReplyLocal; intros; omega)) r.saved ch
    (by unfold Writes Inner; intros; omega) (by unfold SpanAt Inner; intros; omega)
    (p.names.transport ch (by unfold Inner; intros; omega)) b

variable [Separate σ] [StackModel σ]

theorem Parsed.callParts {mode : Bool} (p : Parsed s t m pc tab seen items f)
    (w : Pushed t u 0x472c (pcAt j)) (target : (pcAt j).toNat < memoryLimit σ)
    (lt : i < tab.limit) (arg : dword t 7 = BitVec.ofNat 32 i)
    (name : Fields.CName addr expected) (loc : gpr t 6 = pcAt addr)
    (dst : gpr t 2 = if mode then frameAt s 480 else 0) :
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
  obtain ⟨v,r⟩ := Parts.parts_run (mode := mode) (inv.site partsFound) args
    (p.table.move inv.diff away) lt (by rw [dword,inv.keep 7 (by decide)]; exact arg)
    name ((inv.keep 6 (by decide)).trans loc) ((inv.keep 2 (by decide)).trans dst) batch
  have ch : ∀ {val}, Parts.Returned u v s val → Changed t.external v.external (Inner s) := by
    intro val ret
    exact (inv.diff.widen (by unfold Inner Spills; intros; omega)).trans
      (ret.delta.widen (by unfold Parts.writes Spills BatchArea Inner; intros; omega))
  cases e : Parts.parts tab mode expected i items with
  | none =>
    rw [e,Parts.Result] at r
    have ret := inv.back r.result
    exact ⟨v,p.after ret (ch r) (by unfold Inner ReplyLocal; intros; omega),
      by rw [dword,ret.saved 15 (by decide)]; exact p.zero,by rw [dword,ret.result]; rfl⟩
  | some out =>
    rw [e,Parts.Result] at r
    have ret := inv.back r.1.result
    exact ⟨v,p.batchChange ret (ch r.1) r.2,by rw [dword,ret.result]; rfl⟩

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
