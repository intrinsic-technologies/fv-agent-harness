import Harness.Proofs.HighItemSpec
import Harness.Proofs.HighProjectFrame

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

variable {P : Nat → Prop} {c : Region} {n : Nat}
variable {seen : List Bytes}

variable {items : List Item}

open Transport (SafeReturn CertWalk CertCursor CertStep)
open Projection (Writes Inner)

variable {tab : Table} {f : Fields.Index}
variable {next : List Bytes} {out : List Item}

structure Parsed (s t : X86.State σ) (m : σ) (pc : Nat) (tab : Table) (seen : List Bytes)
    (items : List Item) (f : Fields.Index) : Prop extends At s t pc tab seen items where
  changes : Changed m t.external (Writes s)
  grid : Fields.Grid t.external (frameAt s 224) f
  below : Fields.Below f tab.limit

theorem Parsed.forget (p : Parsed s t m pc tab seen items f) :
    Projection.Parsed s t m pc tab seen items f :=
  ⟨p.toAt.forget,p.changes,p.grid,p.below⟩

theorem Parsed.wrap (p : Projection.Parsed s t m pc tab seen items f)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) : Parsed s t m pc tab seen items f :=
  ⟨At.wrap p.toAt safe walk,p.changes,p.grid,p.below⟩

theorem Parsed.later (p : Parsed s t m pc tab seen items f) (q : CertCursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) (len : gpr u 3 = gpr t 3)
    (rows : gpr u 12 = gpr t 12) (zero : gpr u 15 = gpr t 15) :
    Parsed s u m j tab seen items f :=
  ⟨p.toAt.later q bp sp len rows zero,q.mem.symm ▸ p.changes,q.mem.symm ▸ p.grid,p.below⟩

theorem Parsed.field (p : Parsed s t m pc tab seen items f) (k l : Nat) (hk : k < 20)
    (eq : l+4*k = 224) :
    memLoad t.external (gpr t 5 + (-BitVec.ofNat 64 l)) 32 = BitVec.ofNat 32 (f.get k) :=
  p.forget.field k l hk eq

theorem Parsed.small (p : Parsed s t m pc tab seen items f) (k : Nat) : f.get k ≤ 65536 :=
  p.forget.small k

theorem Parsed.wideField (p : Parsed s t m pc tab seen items f) (k l : Nat) (hk : k < 20)
    (eq : l+4*k = 224) :
    (memLoad t.external (gpr t 5 + (-BitVec.ofNat 64 l)) 32).setWidth 64 =
    BitVec.ofNat 64 (f.get k) :=
  p.forget.wideField k l hk eq

theorem Parsed.str (p : Parsed s t m pc tab seen items f)
    (eq : (tab.row (f.get k)).string = some bs) : StringRow t.external (f.get k) bs :=
  p.forget.str eq

theorem Parsed.present (p : Parsed s t m pc tab seen items f)
    (eq : (tab.row (f.get k)).string = some bs) : f.get k ≠ 0 :=
  p.forget.present eq

theorem Parsed.scratch {val : BitVec n} (p : Parsed s t m pc tab seen items f)
    (q : InReply s u j 0) (w : Checked.PutBlock t u j x val) (ch : Changed t.external u.external P)
    (loc : ∀ l, P l → (stackPtr s).toNat ≤ l+144 ∧ l+128 < (stackPtr s).toNat) :
    Parsed s u m j tab seen items f :=
  Parsed.wrap (p.forget.scratch q.toInReply w.toPutBlock ch loc) q.safe q.cert

structure Calling (s t : X86.State σ) (m : σ) (pc : Nat) (tab : Table) (seen : List Bytes)
    (items : List Item) (f : Fields.Index) : Prop extends Parsed s t m pc tab seen items f where
  key : memLoad t.external (frameAt s 128) 64 = BitVec.ofNat 64 (f.get 14)
  payload : memLoad t.external (frameAt s 136) 64 = BitVec.ofNat 64 (f.get 16)

theorem Calling.forget (p : Calling s t m pc tab seen items f) :
    Projection.Calling s t m pc tab seen items f :=
  ⟨p.toParsed.forget,p.key,p.payload⟩

theorem Calling.wrap (p : Projection.Calling s t m pc tab seen items f)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) : Calling s t m pc tab seen items f :=
  ⟨Parsed.wrap p.toParsed safe walk,p.key,p.payload⟩

theorem Calling.later (p : Calling s t m pc tab seen items f) (q : CertCursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) (len : gpr u 3 = gpr t 3)
    (rows : gpr u 12 = gpr t 12) (zero : gpr u 15 = gpr t 15) :
    Calling s u m j tab seen items f :=
  ⟨p.toParsed.later q bp sp len rows zero,q.mem.symm ▸ p.key,q.mem.symm ▸ p.payload⟩

theorem Parsed.spills (p : Parsed s t m pc tab seen items f)
    (r : After t u j x) (ch : Changed t.external u.external (Spills t k)) (le : k ≤ 34)
    (walk : CertWalk t u) : Parsed s u m j tab seen items f :=
  Parsed.wrap (p.forget.spills r ch le) p.safe (p.cert.join walk)

theorem Parsed.remembered (p : Parsed s t m pc tab seen items f)
    (r : After t u j x) (ch : Changed t.external u.external (RememberChanges t))
    (ids : Seen u.external next)
    (walk : CertWalk t u) : Parsed s u m j tab next items f :=
  Parsed.wrap (p.forget.remembered r ch ids) p.safe (p.cert.join walk)

theorem Calling.spills (p : Calling s t m pc tab seen items f)
    (r : After t u j x) (ch : Changed t.external u.external (Spills t k)) (le : k ≤ 34)
    (walk : CertWalk t u) : Calling s u m j tab seen items f :=
  Calling.wrap (p.forget.spills r ch le) p.safe (p.cert.join walk)

theorem Calling.remembered (p : Calling s t m pc tab seen items f)
    (r : After t u j x) (ch : Changed t.external u.external (RememberChanges t))
    (ids : Seen u.external next)
    (walk : CertWalk t u) : Calling s u m j tab next items f :=
  Calling.wrap (p.forget.remembered r ch ids) p.safe (p.cert.join walk)

theorem Parsed.batchChange (p : Parsed s t m pc tab seen items f)
    (r : After t u j x) (ch : Changed t.external u.external (Inner s)) (b : Batch s u.external out)
    (walk : CertWalk t u) : Parsed s u m j tab seen out f :=
  Parsed.wrap (p.forget.batchChange r ch b) p.safe (p.cert.join walk)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
