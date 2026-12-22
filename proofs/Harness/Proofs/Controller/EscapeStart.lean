import Harness.Proofs.Controller.EscapeLoop
import Harness.Proofs.Controller.EscapeEntry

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

variable [Separate σ] [StackModel σ]

theorem encode (p : At img s 0xb8e escapeSP) (f : Routines img ed)
    (r : Constants s ed) (bp : gpr s 5 = escapeBP) (src : Stable s (gpr s 7) raw)
    (buf : Buffer s d) (len : dword s 6 = word32 raw.length) (small : raw.length < 2^32) :
    ∃ t, Encoded img s t d raw := by
  obtain ⟨a,pa,ea,fa⟩ := atb8e (p.start f.escape)
  obtain ⟨b,pb,eb,fb⟩ := atb90 pa
  obtain ⟨c,pc,ec⟩ := atb94 pb
  rw [fb,fa,len] at pc
  rw [fa,len] at eb
  by_cases empty : raw = []
  · subst raw
    have ok : Compiled.Cursor (escapeCode ed) s c 0xc3e := pc
    refine ⟨c,p.read ok (by rw [ec,eb,ea]; rfl),?_,?_⟩
    · rw [octet,ec,eb,ite_eq_left (show d.length + (Harness.escape []).length ≤ maxRequest from buf.size)]
      exact narrow 1 (gpr a 12)
    · intro _; simpa [Harness.escape] using unchanged buf ok.mem
  · have more : 0 ≠ raw.length := by simpa [eq_comm] using empty
    have nz : (word32 raw.length == 0) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro e
      have nat := natWord32 small
      rw [e] at nat; exact more nat
    rw [nz] at pc eb
    obtain ⟨u,pu,eu⟩ := atb9a pc
    obtain ⟨v,pv,ev⟩ := atb9d pu
    obtain ⟨w,pw,ew⟩ := atba0 pv
    obtain ⟨m,pm,em⟩ := atba3 pw
    obtain ⟨z,pz,ez⟩ := atba6 pm
    obtain ⟨q,pq,eq⟩ := atbac pz
    have len' : dword u 6 = word32 raw.length := by rw [dword,eu,ec,eb,ea]; exact len
    rw [len',widen32 small] at ev
    have path := p.read pq (by rw [eq,ez,em,ew,ev,eu,ec,eb,ea]; rfl)
    have reg : Encoding q 0 raw.length := by
      refine ⟨?_,?_,?_,?_,?_⟩
      · rw [eq,ez,em,ew,ev,eu,ec,eb,ea]; exact bp
      · rw [eq,ez,em,ew,ev]; rfl
      · rw [eq,ez,em,ew,ev]; rfl
      · rw [eq,ez]; rfl
      · rw [octet,eq,ez,em,ew,ev,eu,ec,eb,ite_eq_right more]; exact narrow 0 _
    have ptr : gpr q 3 = gpr s 7 := by rw [eq,ez,em,ew,ev,eu,ec,eb,ea]; rfl
    have start : At img q (loopPoint 0 raw.length) escapeSP := by
      rw [loopPoint,ite_eq_right more]; exact path.last
    obtain ⟨t,pt⟩ := encodeLoop start f (r.move path.delta) reg
      (by rw [ptr]; exact src.move path.delta) (unchanged buf pq.mem) (Nat.zero_add _) small
    exact ⟨t,path.join pt.flow,pt.flag,pt.buf⟩

end Writing

end JobChannel.Controller
