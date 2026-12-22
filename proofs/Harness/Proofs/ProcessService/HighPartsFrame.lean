import Harness.Proofs.ProcessService.HighPartsOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v ancestor : X86.State σ} {i j k n pc obj addr stop : Nat} {x : Word}
  {P : Nat → Prop} {mode : Bool} {items : List Item} {f : Fields.Index}
  {tab : Table} {bs xs ys expected : Bytes}

structure Anchor (s t ancestor : X86.State σ) (pc : Nat) : Prop
    extends Parts.At s t ancestor pc where
  safe : SafeReturn (stackTop s)
  cert : CertWalk s t

theorem Anchor.later (p : Anchor s t ancestor pc) (q : CertCursor partsCode t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) : Anchor s u ancestor j :=
  ⟨p.toAt.later q.toCursor bp sp,p.safe,p.cert.join q.cert⟩

theorem Anchor.after (p : Anchor s t ancestor pc) (r : After t u j x)
    (d : Changed t.external u.external P) (off : ∀ l, P l → touched s ancestor l)
    (path : CertWalk t u) : Anchor s u ancestor j :=
  ⟨p.toAt.after r d off,p.safe,p.cert.join path⟩

theorem Anchor.afterNested (p : Anchor s t ancestor pc) (r : After t u j x)
    (d : Changed t.external u.external (nested s)) (path : CertWalk t u) : Anchor s u ancestor j :=
  ⟨p.toAt.afterNested r d,p.safe,p.cert.join path⟩

structure Active (s t ancestor : X86.State σ) (pc obj i : Nat) (mode : Bool) (items : List Item) :
    Prop extends Anchor s t ancestor pc where
  index : dword t 12 = BitVec.ofNat 32 i
  base : gpr t 13 = values
  ptr : gpr t 3 = if mode then frameAt ancestor 480 else 0
  label : gpr t 14 = gpr s 6
  one : dword t 15 = 1
  masks : memLoad t.external (frameAt s 44) 32 = forbidden mode
  empties : memLoad t.external (frameAt s 48) 32 = allowEmpty mode
  stop : memLoad t.external (frameAt s 56) 64 = cell obj 4
  batch : Batch ancestor t.external items

theorem Active.forget (p : Active s t ancestor pc obj i mode items) :
    Parts.Active s t ancestor pc obj i mode items :=
  ⟨p.toAt,p.index,p.base,p.ptr,p.label,p.one,p.masks,p.empties,p.stop,p.batch⟩

theorem Active.ofFrame (p : Parts.Active s t ancestor pc obj i mode items)
    (a : Anchor s t ancestor pc) : Active s t ancestor pc obj i mode items :=
  ⟨a,p.index,p.base,p.ptr,p.label,p.one,p.masks,p.empties,p.stop,p.batch⟩

theorem Active.later (p : Active s t ancestor pc obj i mode items) (q : CertCursor partsCode t u j)
    (sp : gpr u 4 = gpr t 4) (keep : Kept t u) : Active s u ancestor j obj i mode items :=
  .ofFrame (p.forget.later q.toCursor sp keep) (p.toAnchor.later q (keep 5 (by decide)) sp)

theorem Active.returning {next : List Item} (p : Active s t ancestor pc obj i mode items)
    (q : Anchor s u ancestor j) (keep : Kept t u)
    (diff : Changed t.external u.external P)
    (bound : ∀ l, P l → middle s l ∨ BatchArea ancestor l)
    (batch : Batch ancestor u.external next) : Active s u ancestor j obj i mode next :=
  .ofFrame (p.forget.returning q.toAt keep diff bound batch) q

theorem Active.resume (p : Active s t ancestor pc obj i mode items)
    (q : Anchor s u ancestor j) (keep : Kept t u)
    (diff : Changed t.external u.external P) (bound : ∀ l, P l → middle s l) :
    Active s u ancestor j obj i mode items :=
  .ofFrame (p.forget.resume q.toAt keep diff bound) q

structure Checked (s t ancestor : X86.State σ) (pc obj i : Nat) (mode : Bool) (items : List Item)
    (f : Fields.Index) : Prop extends Active s t ancestor pc obj i mode items where
  fields : Fields.Grid t.external (fieldsAt s) f

theorem Checked.later (p : Checked s t ancestor pc obj i mode items f)
    (q : CertCursor partsCode t u j) (sp : gpr u 4 = gpr t 4) (keep : Kept t u) :
    Checked s u ancestor j obj i mode items f :=
  ⟨p.toActive.later q sp keep,q.mem.symm ▸ p.fields⟩

theorem Checked.resume (p : Checked s t ancestor pc obj i mode items f)
    (q : Anchor s u ancestor j) (keep : Kept t u)
    (diff : Changed t.external u.external (nested s)) : Checked s u ancestor j obj i mode items f :=
  ⟨p.toActive.resume q keep diff (by unfold nested middle; intros; omega),p.args.gridMove p.fields diff⟩

structure Setup (s t ancestor : X86.State σ) (pc : Nat) : Prop extends Anchor s t ancestor pc where
  localOnly : Changed s.external t.external (Spills s 33)

theorem Setup.forget (p : Setup s t ancestor pc) : Parts.Setup s t ancestor pc :=
  ⟨p.toAt,p.localOnly⟩

theorem Setup.later (p : Setup s t ancestor pc) (q : CertCursor partsCode t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) : Setup s u ancestor j :=
  ⟨p.toAnchor.later q bp sp,q.mem.symm ▸ p.localOnly⟩

theorem Setup.batch (p : Setup s t ancestor pc) (b : Batch ancestor s.external items) :
    Batch ancestor t.external items := p.forget.batch b

def Result (s t ancestor : X86.State σ) (out : Option (List Item)) :=
  Parts.Result s t ancestor out ∧ CertWalk s t

def Reject (s ancestor : X86.State σ) := ∃ t, Result s t ancestor none

variable [Separate σ]

theorem Setup.localWrite (p : Setup s t ancestor pc) (k : Nat) (le : k ≤ 144)
    (size : n ≤ 8) : DataWritable t (gpr t 5 + (-BitVec.ofNat 64 k)) n :=
  p.forget.localWrite k le size

theorem Setup.store {v : BitVec n} (p : Setup s t ancestor pc)
    (w : Decode.Checked.PutBlock t u j (frameAt s k) v) (lo : 40+n/8 ≤ k) (hi : k ≤ 144)
    (size : n ≤ 64) (whole : n%8 = 0) :
    Setup s u ancestor j ∧ Changed t.external u.external (SpanAt (frameAt s k) (n/8)) ∧
      memLoad u.external (frameAt s k) n = v := by
  obtain ⟨a,d,e⟩ := p.forget.store w.toPutBlock lo hi size whole
  exact ⟨⟨⟨a.toAt,p.safe,p.cert.join (.one w.cert)⟩,a.localOnly⟩,d,e⟩

variable [StackModel σ]

theorem finish {val : BitVec 32} (p : Anchor s t ancestor 0x48a4) (eq : dword t 15 = val) :
    ∃ u, Returned s u ancestor val ∧ u.external = t.external ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := x48a4 (CertCursor.start p.site)
  obtain ⟨b,hb,gb⟩ := x48a7 ha
  have endState : Decode.Checked.Exiting partsCode s b 0x48ab 6 t.external (val.setWidth 64) := by
    refine ⟨⟨hb.toSite,p.path.join hb.path,hb.mem,?_,by intros; omega,?_⟩,p.cert.join hb.cert⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 104 = _
      rw [p.sp,BitVec.sub_add_cancel]
    · rw [gb,ga,eq]; rfl
  have layout := restore p.args.room p.args.loaded p.args.target p.delta
    (by have := p.args.above; have := p.args.parent.depth; have := p.args.parent.localNat 480 (by decide); unfold touched scratch BatchArea; intros; omega)
  obtain ⟨u,r,walk⟩ := partsRestore layout endState p.safe
  exact ⟨u,⟨by rw [r.mem]; exact r,r.mem.symm ▸ p.total⟩,r.mem,walk⟩

theorem reject (p : Anchor s t ancestor 0x48a1) : Reject s ancestor := by
  obtain ⟨a,ha,ga⟩ := x48a1 (CertCursor.start p.site)
  rw [BitVec.xor_self] at ga
  have pa := p.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨u,pu,_,walk⟩ := finish (val := 0) pa (by rw [dword,ga]; rfl)
  exact ⟨u,pu,walk⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts.Certified
