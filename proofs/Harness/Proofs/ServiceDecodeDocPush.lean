import Harness.Proofs.ServiceDecodeDocAttach
import Harness.Proofs.ServiceDecodeCloseRestart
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
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc
variable {book book' : Archive} {fs : List Parent} {f : Parent} {key : Bytes}
  {r : Kid} {again : Resume} {o : Atom.Output}

theorem afterPush (p : Position raw j xs) (ok : Atom.Sound xs o)
    (yes : o.descend = true) (q : Atom.Finish s t u raw.length i j fs.length o)
    (wait : Waiting s raw u.external book i j key fs)
    (diff : Changed u.external v.external
      (fun k => Close.Restart s k ∨ SpanAt (nest s fs.length) 4 k))
    (slot : field32 v.external (nest s fs.length) i) :
    Pending s raw v.external book (i+1) (raw.length-o.rest.length)
      (⟨i,o.kind,key,j,[]⟩::fs) := by
  have hi := q.high
  have fit : j ≤ 4194304 := by
    have := q.cursor.fit
    have := (p.atom ok).2.2
    omega
  have keep := Keep.push q.args hi fit q.more
  have cell0 := cell_nat hi (k := 0) (by decide)
  have cell8 := cell_nat hi (k := 8) (by decide)
  have cell12 := cell_nat hi (k := 12) (by decide)
  have safe : KeepKey s i j fs.length
      (fun k => Close.Restart s k ∨ SpanAt (nest s fs.length) 4 k) := by
    refine ⟨⟨?_,keep.slots⟩,?_⟩
    · intro k h
      exact keep.off k (by unfold Protected at h ⊢; omega)
    · intro k h
      unfold SpanAt at h
      exact keep.off k (by unfold Protected; omega)
  have data : DataAt u.external i j j o.kind none :=
    ⟨q.data.tag,q.data.start,fun _ e => by cases e⟩
  rw [Pending]
  refine ⟨⟨q.low,Nat.lt_succ_self _,(ok.openCase yes).1,
    data.move hi fit diff ?_ (Nat.le_refl _),slot,Kids.empty ..,Forest.empty ..⟩,
    Family.init p ok yes,wait.move q.args hi fit q.more diff safe (fun _ _ => rfl)⟩
  intro k h
  unfold SpanAt at h
  exact keep.off k (by unfold Protected; omega)

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
