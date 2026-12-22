import Harness.Proofs.Controller.PlanBranch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Dispatch
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes}
variable {cnt turn before current num : Nat} {args extra prior history : Bytes}
  {batch todo xs : List Harness.Item} {records : List Harness.Record} {entry : Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing

variable [StackModel σ] [Separate σ]

theorem sizeRows (p : At img s 0x220 driveSP) (f : Routines img ed)
    (r : Constants s ed) (h : Sizing s n turn before idx)
    (buf : Buffer s d) (rows : Pending s (idx+1) items) (len : idx+1+items.length = n) :
    ∃ t, Sized img s t n turn before d items := by
  induction items generalizing idx s d with
  | nil =>
    have end_ : idx+1 = n := len
    obtain ⟨a,pa,sp,cmp⟩ := compareCount p f h (by omega)
    have prev := p.read pa sp
    have next := prev.last
    rw [checkPC,ite_eq_right (by omega : ¬ idx+1 < n)] at next
    rw [end_] at cmp
    obtain ⟨t,q⟩ := allRows next f cmp (unchanged buf pa.mem)
    exact ⟨t,q.prepend prev⟩
  | cons x xs ih =>
    rw [List.length_cons] at len
    have lt : idx+1 < n := by omega
    obtain ⟨a,pa,sp,cmp⟩ := compareCount p f h (by omega)
    rw [checkPC,ite_eq_left lt] at pa
    have cmpPath := p.read pa sp
    obtain ⟨b,pb,q,arg,b0⟩ := saveNext cmpPath.last f cmp lt (unchanged buf pa.mem)
    have prev := cmpPath.join pb
    have entries := moveRows rows prev.delta
    rw [Pending] at entries
    obtain ⟨⟨pos,seen,head⟩,rest⟩ := entries
    obtain ⟨c,raw,pc,post,sz,value,written⟩ :=
      sizeNext prev.last f (r.move prev.delta) q arg head b0
    obtain ⟨u,pu,sp',state,flag⟩ := checkReserve (d := d) (item := x) pc.last f post value
    have pass := pc.extend pu sp'
    have first := prev.join pass
    have next := pass.last
    by_cases fit : d.length + x.reserve ≤ maxRequest
    · rw [backPC,ite_eq_left fit] at next
      obtain ⟨t,q⟩ := ih next (r.move first.delta) state (unchanged (written fit) pu.mem)
        (moveRows rest pass.delta) (by omega)
      exact ⟨t,q.cons first sz⟩
    · rw [backPC,ite_eq_right fit] at next
      obtain ⟨t,pt,batch,limit⟩ := lateLimit next f state.toBatch state.limit flag
      exact ⟨t,tooLarge (first.join pt) batch limit fit⟩

end Dispatch

end JobChannel.Controller
