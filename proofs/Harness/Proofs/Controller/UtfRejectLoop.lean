import Harness.Proofs.Controller.UtfRejectRange
import Harness.Proofs.Controller.UtfRejectTrail
import Harness.Proofs.Controller.UtfRejectShort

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

namespace UTF8
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ch y₀ b₀ : UInt8} {ys rest tail : Bytes}

variable [StackModel σ]

theorem parseScalar (p : Site utfCode s 0xa27) (r : Scan s raw)
    (x : gpr s 9 = ch.toBitVec.setWidth 64) (flag : octet s 1 = 1) (safe : ¬ Reject s) :
    ∃ y ys rest, raw = (y :: ys) ++ rest ∧ Scalar ch y ys := by
  have range : 0xc2 ≤ ch.toNat ∧ ch.toNat ≤ 0xf4 := by
    by_cases h : 0xc2 ≤ ch.toNat ∧ ch.toNat ≤ 0xf4
    · exact h
    exact (safe (rejectLead p x flag h)).elim
  obtain ⟨a,pa,ea⟩ := gate p range x
  have scan : Scan a raw := r.move pa.mem (by rw [ea]; rfl)
    (by rw [dword,ea]; rfl) (by rw [ea]; rfl)
  obtain ⟨b,pb,fb,rb,k,len,mark⟩ := count pa.toSite scan (ch := ch) (by rw [ea]; exact x)
  have good : ¬ Reject b :=
    fun bad => safe (bad.before (pa.join pb) (((Fixed.refl s).write ea).then fb))
  obtain ⟨y,ys,rest,t,eq,size,site,state,lead,one,ok⟩ :=
    afterWidth pb.toSite rb k len (by rw [octet,mark,ea]; exact flag) good
  have src : ByteSource t (gpr t 7) (y :: (ys ++ rest)) := state.src
  have g := (guardsOrReject site lead src one).resolve_right ok
  obtain ⟨u,pu,fu,ru⟩ := special site g state lead
  obtain ⟨v,pv,fv,rv⟩ := startTrail pu.toSite ru
  have trailOK : ∀ z ∈ y :: ys, Continuation z := by
    by_cases all : ∀ z ∈ y :: ys, Continuation z
    · exact all
    exact (ok ((rejectTrail pv.toSite rv all).before (pu.join pv) (fu.then fv))).elim
  exact ⟨y,ys,rest,eq,range.1,range.2,size,trailOK,g.shortest3,g.scalar3,g.shortest4,g.scalar4⟩

theorem unitsOfNoReject (p : Site utfCode s 0xa0a) (r : Scan s raw)
    (safe : ¬ Reject s) : Units raw := by
  induction raw using (_root_.measure (fun b : Bytes => b.length)).wf.induction generalizing s with
  | h raw ih =>
    cases raw with
    | nil => exact .nil
    | cons x rest =>
      have nz : x ≠ 0 := by
        intro eq
        subst x
        exact safe (rejectNull p r)
      obtain ⟨a,pa,fa,ra,k,flag⟩ := lead p r nz
      have good : ¬ Reject a := fun bad => safe (bad.before pa fa)
      by_cases small : x.toNat < 128
      · rw [branch,ite_eq_left small] at pa
        obtain ⟨b,pb,fb,rb⟩ := ascii pa.toSite ra
        exact .ascii nz small (ih rest (Nat.lt_succ_self rest.length) pb.toSite rb (fun h => good (h.before pb fb)))
      rw [branch,ite_eq_right small] at pa
      obtain ⟨y,ys,tail,eq,first⟩ := parseScalar pa.toSite ra k flag good
      subst rest
      obtain ⟨t,pt,ft,rt⟩ := multibyte p first r
      have smaller : tail.length < (x :: ((y :: ys) ++ tail)).length := by
        rw [List.length_cons,List.length_append]; omega
      exact .more first (ih tail smaller pt.toSite rt (fun h => safe (h.before pt ft)))

theorem rejectLoop (p : Site utfCode s 0xa0a) (r : Scan s raw)
    (bad : Harness.text raw ≠ true) : Reject s := by
  by_cases fail : Reject s
  · exact fail
  exact (bad (unitsOfNoReject p r fail).text).elim

end UTF8

end JobChannel.Controller
