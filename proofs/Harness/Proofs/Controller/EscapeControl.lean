import Harness.Proofs.Controller.EscapeCheck
import Harness.Proofs.Controller.EscapeToken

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

theorem controlByte (p : At img s 0xbb8 escapeSP) (f : Routines img ed) (r : Constants s ed)
    (value : dword s 0 = word32 ch.toNat) (bp : gpr s 5 = escapeBP) (b : Buffer s d) :
    ∃ t, Checked img s t escapeSP 0xc20 0xc3e d (control ch) := by
  obtain ⟨m,pm,km,bm,mem⟩ := makeToken p f r value bp b
  obtain ⟨a,pa,ea⟩ := atbdc (pm.last.start f.escape)
  obtain ⟨u,pu,eu⟩ := atbe0 pa
  obtain ⟨v,pv,ev⟩ := atbe5 pu
  have prev := pm.extend pv (by rw [ev,eu,ea]; rfl)
  have arg : gpr v 7 = tokenAddr := by rw [ev,eu,ea,km.bp,bp]; rfl
  have len : dword v 6 = word32 (control ch).length := by rw [dword,ev,eu]; rfl
  have src : ByteSource v tokenAddr (control ch) :=
    ⟨tokenRead prev.last.space,by rw [pv.mem]; exact mem⟩
  have input := Supply.stack src (by rw [prev.last.depth]; decide)
    (by rw [prev.last.depth]; decide) (by change tokenAddr.toNat+6 ≤ 2^64; decide)
  obtain ⟨z,w⟩ := write (j := 0xc1c) prev.last f.append (invokec17 f.escape)
    (unchanged bm pv.mem) arg len (by change 6 < 2^32; decide) input
  obtain ⟨t,pt⟩ := w.test prev.last f.escape checkc1c
  exact ⟨t,pt.before prev (((km.write ea).write eu).same ev)⟩

end Writing

end JobChannel.Controller
