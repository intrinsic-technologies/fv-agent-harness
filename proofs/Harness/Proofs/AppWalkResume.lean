import Harness.Proofs.AppWalkPost

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Http.Cpu ServiceElf.Code
open _root_.JobChannel.Harness
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {root s t a : Slot.CPU} {key : Option Bytes} {loop : Main.Loop}
  {book : History.State} {wire raw : Bytes}

private theorem dataAfter (h : Data a book)
    (post : PostBack a t raw) (map : Mapped ServiceElf.image t) :
    Data t book := by
  let P := fun j => (0x10002e000 ≤ j ∧ j < 0x10002e010) ∨
    (0x10002e078 ≤ j ∧ j < 0x100166691) ∨ 0x100fe7db0 ≤ j
  have ch := asDelta post.change map
  have d : History.Machine.Delta a.external t.external P := by
    refine ⟨?_,ch.live,ch.rights⟩
    intro x stable
    unfold P at stable
    by_cases low : x.toNat < 0x10002e000
    · exact post.change.other _ (.inl low)
    by_cases table : x.toNat < 0x10002e078
    · exact post.fixed.tables _ (by omega) table
    exact post.keep _ (by omega) (by omega)
  have free : History.Machine.Free P 0x1008a7750 0x1008a7754 := by
    intro j l r; unfold P; omega
  refine ⟨d.live h.layout,h.constants.move d ?_,h.tools.move d ?_,h.rep.move d ?_,
    (d.load 0x1008a7750 32 (by decide) free).trans h.sentinel⟩ <;>
    intro j l r <;> unfold P <;> omega

private theorem staticAfter (h : Static root a)
    (post : PostBack a t raw) :
    Static root t := by
  refine ⟨h.change.then (post.change.expand (by decide) (Nat.le_of_lt (stackPtr a).isLt)),
    fun x l r => (post.fixed.tables x l (by omega)).trans (h.pointers x l r),?_,
    fun z => post.arena (h.arena z)⟩
  intro x l r
  right
  let i := x.toNat - 0x10016067c
  have len : i < (List.replicate 16396 (0 : UInt8)).length := by
    rw [List.length_replicate]; unfold i; omega
  have eq : bump inBuf i = x := by
    apply BitVec.eq_of_toNat_eq
    rw [History.Machine.addr]
    all_goals simp only [show inBuf.toNat = 0x10016067c by rfl,i]; omega
  have value := post.input i len
  rw [eq,List.getElem_replicate] at value
  exact value

theorem resumeFrame (h : Posting root s a key loop wire)
    (post : PostBack a t raw) :
    ServiceElf.Code.Context root t key loop.history ∧ At t 0x4aed ∧ Flight t key loop ∧ gpr t 3 = rawPtr := by
  have c := h.source.ctx
  have distance := h.call.distance
  have stack := c.stack
  have high : 0x103ef1000 ≤ (stackPtr a).toNat := by omega
  have sp := post.sp.trans h.call.sp
  have bp := (post.kept 5 (by decide)).trans (h.keep _ (by decide))
  have ch : Binary.Change s t 0x10002e000 (stackPtr s).toNat :=
    (h.call.delta.expand (by omega) (Nat.le_refl _)).then
      (post.change.expand (by decide) (by omega))
  have map := post.change.mapped h.call.frame.mapped (by rw [ServiceElf.address,ServiceElf.width]; decide) (by decide)
  have keyA := c.keyHeld.stack h.call.delta high
  have pres : PreservesPrivate a t := by
    intro x hx
    rcases hx with ⟨l,r⟩|⟨l,r⟩
    · change 0x100de79a4 ≤ _ at l
      change _ < 0x100de7db0 at r
      exact post.keep _ (by omega) (by omega)
    · exact post.fixed.page _ l r
  have save := h.source.saved.move c (Above.ofChange ch (Nat.le_refl _)) bp
    ((post.kept.d _ (by decide)).trans (h.keep.dword _ (by decide)))
    ((post.kept _ (by decide)).trans (h.keep _ (by decide)))
    ((post.kept.d _ (by decide)).trans (h.keep.dword _ (by decide)))
    ((post.kept _ (by decide)).trans (h.keep _ (by decide)))
  exact ⟨⟨c.base.move ch (by rw [←c.base.dist]; omega) sp bp,by rw [sp]; exact c.stack,
    staticAfter (c.staticData.move h.call.delta (by omega)) post,c.erase.move ch,keyA.move pres,
    dataAfter (c.history.move h.call.delta h.call.frame.mapped (by omega)) post map,c.cold⟩,
    ⟨map,post.ready,h.call.frame.wide,post.rip⟩,save,(post.kept _ (by decide)).trans h.arg⟩

theorem resumeResult {u : Slot.CPU} (h : Posting root s a key loop wire)
    (post : PostBack a t raw)
    (pu : Http.Cpu.Path t u (if (dword t 0).toNat = 0 then 0x4bf6 else 0x4af5))
    (gu : gpr u = gpr t) :
    if raw = [] then Rejected root u key else Response root u key loop raw := by
  obtain ⟨c,_,save,addr⟩ := resumeFrame h post
  have ctx := c.path pu (congrFun gu 4) (congrFun gu 5)
  have small : raw.length ≤ 0x400000 := post.bound
  have len : (dword t 0).toNat = raw.length := by
    rw [dword,post.answer,BitVec.toNat_setWidth,BitVec.toNat_ofNat]; omega
  simp only [len,List.length_eq_zero_iff] at pu
  split
  · rename_i empty
    rw [ite_eq_left empty] at pu
    exact ⟨_,ctx,pu.toAt,(congrFun gu 13).trans save.status⟩
  · rename_i ok
    rw [ite_eq_right ok] at pu
    exact ⟨ctx,save.kept c (fun _ _ => by rw [pu.mem]) (fun i _ => congrFun gu i),
      pu.toAt,(congrFun gu 3).trans addr,by rw [dword,gu]; exact len,small,
      by rw [pu.mem]; exact post.bytes⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
