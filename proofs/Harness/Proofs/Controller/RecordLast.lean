import Harness.Proofs.Controller.RecordClosing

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes} {l : Label}

def Last (img : ByteArray) (ed : Edition) (origin : X86.State σ) (i j : Nat) (raw : Bytes) :=
  ∀ {s : X86.State σ} {d : Bytes}, At img s i recordSP → Constants s ed →
    Upper s (recordSP+8) (savedMain origin [pcAt j]) → Buffer s d →
    ∃ t, Done img origin s t j d raw

variable [StackModel σ] [Separate σ]

theorem end890 (f : Routines img ed) (low : (pcAt j).toNat < 0x100100000) :
    Last img ed origin 0x890 j Label.closeMsg.bytes := by
  intro s d p r old buf
  obtain ⟨a,pa,ea⟩ := at890 (p.start f.record)
  obtain ⟨b,pb,eb⟩ := at897 pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = constantAt ed Label.closeMsg.address := by rw [eb,ea]; rfl
  have len : dword b 6 = word32 Label.closeMsg.bytes.length := by rw [dword,eb]; rfl
  obtain ⟨t,pt⟩ := closeRecord prev.last f (old.move prev.delta.change (by decide)) low
    (unchanged buf pb.mem) arg len (by decide) ((r.move prev.delta).string .closeMsg)
  exact ⟨t,pt.before prev.route (prev.delta.widen (by decide))⟩

theorem end9c9 (f : Routines img ed) (low : (pcAt j).toNat < 0x100100000) :
    Last img ed origin 0x9c9 j Label.closeCall.bytes := by
  intro s d p r old buf
  obtain ⟨a,pa,ea⟩ := at9c9 (p.start f.record)
  obtain ⟨b,pb,eb⟩ := at9d0 pa
  obtain ⟨q,pq,eq⟩ := at9d5 pb
  have prev := p.read pq (by rw [eq,eb,ea]; rfl)
  have arg : gpr q 7 = constantAt ed Label.closeCall.address := by rw [eq,eb,ea]; rfl
  have len : dword q 6 = word32 Label.closeCall.bytes.length := by rw [dword,eq,eb]; rfl
  obtain ⟨t,pt⟩ := closeRecord prev.last f (old.move prev.delta.change (by decide)) low
    (unchanged buf pq.mem) arg len (by decide) ((r.move prev.delta).string .closeCall)
  exact ⟨t,pt.before prev.route (prev.delta.widen (by decide))⟩

omit [Separate σ] in
theorem Checked.finish (q : Checked img s t recordSP i 0x9da d raw) (f : Routines img ed)
    (r : Constants s ed) (old : Upper s (recordSP+8) (savedMain origin [pcAt j]))
    (low : (pcAt j).toNat < 0x100100000) (last : Last img ed origin i j data) :
    ∃ u, Done img origin s u j d (raw ++ data) := by
  have keep := old.move q.flow.delta.change (by decide)
  by_cases fit : d.length + raw.length ≤ maxRequest
  · obtain ⟨u,h⟩ := last (q.good fit) (r.move q.flow.delta) keep (q.buf fit)
    exact ⟨u,h.add q.flow.route (q.flow.delta.widen (by decide))⟩
  · have bad : ¬d.length + (raw ++ data).length ≤ maxRequest := by rw [List.length_append]; omega
    obtain ⟨u,h⟩ := failed (q.bad fit) f keep low bad
    exact ⟨u,h.before q.flow.route (q.flow.delta.widen (by decide))⟩

end Writing

end JobChannel.Controller
