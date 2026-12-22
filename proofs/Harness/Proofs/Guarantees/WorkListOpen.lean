import Harness.Proofs.Guarantees.WorkListState
import Harness.Proofs.Guarantees.WorkListPaths

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness
open Harness.Spec.Headline
open Harness.Proofs.ProcessWorkspace.WorkList (Traces flag)
open ToolsEffects (body19ce body19ceFound body1e7f body1e7fFound body2000Found)

variable {root s t : CPU} {a : Tools.Action} {f : JobChannel.Harness.Frame} {xs : Bytes}
  {P : CPU → CPU → Prop} {n k : Nat} {r : KernelRun} {e : ResultIO.Event}

private theorem caller (entry : Entry s f a) : Caller s s a := by
  have ok := (Tools.prepare_safe entry.prepared).first.2
  refine ⟨.same rfl rfl,entry.low,entry.space,entry.bp,entry.buf.image,entry.first,ok.1,?_⟩
  obtain ⟨p,eq,_,clean,_⟩ := (ToolsArgs.canonical_buffer ok).layout
  rwa [List.append_cancel_right eq]

theorem startVia (m : Movement P) (tr : Traces) (entry : Entry s f a) (dir : a.tool = .listDir) :
    ∃ t, P s t ∧ Opening s t a := by
  have atStart : Binary.Site body19ce s 0x1a2f :=
    ⟨entry.ready,by rw [entry.ip,dir]; rfl,wide,entry.buf.image.code body19ceFound⟩
  obtain ⟨t,path,regs⟩ := tr.opening atStart
  have same := (caller entry).same path.mem
    (by change gpr t 4 = _; rw [regs]; rfl) (by rw [regs]; rfl)
  have nr : gpr t 0 = 4 := by rw [regs]; rfl
  have request : Request t 0x1a42 := by
    refine ⟨path.ready,same.image,path.rip,by decide,by rw [nr]; decide,?_,?_⟩
    · rw [nr]; intro absurd; exfalso; revert absurd; decide
    · intro j h
      unfold destinations at h
      rw [nr] at h
      exact False.elim h
  refine ⟨t,m.inside path.route,same,request,nr,?_,?_,?_,?_,.fit (entry.buf.same path.mem)⟩
  all_goals rw [regs]; rfl

theorem readDestination (nr : gpr s 0 = 11) (ptr : gpr s 6 = 0x100040350)
    (cap : gpr s 2 = 8192) :
    ∀ j, destinations s j → 0x100030200 ≤ j ∧ j < 0x100047000 := by
  intro j h
  unfold destinations at h
  rw [nr,ptr,cap] at h
  change 0x100040350 ≤ j ∧ j < 0x100040350 + 4096 at h
  omega

theorem toRequest (m : Movement P) (tr : Traces) (site : Binary.Site body19ce s 0x1a7a)
    (h : Caller root s a) (buf : Accum s xs)
    (base : gpr s 13 = 0x10000c000) (handle : gpr s 14 = 2) (input : gpr s 15 = 0x100040350)
    (saved : memLoad s.external (flag s) 64 = 1) :
    ∃ t, P s t ∧ Reading root t a xs := by
  obtain ⟨t,path,regs⟩ := tr.request site
  have same := h.same path.mem (by change gpr t 4 = _; rw [regs]; rfl) (by rw [regs]; rfl)
  have nr : gpr t 0 = 11 := by rw [regs]; rfl
  have ptr : gpr t 6 = 0x100040350 := by rw [regs]; exact input
  have cap : gpr t 2 = 8192 := by rw [regs]; rfl
  have request : Request t 0x1a8a := by
    refine ⟨path.ready,same.image,path.rip,by decide,by rw [nr]; decide,?_,?_⟩
    · rw [nr]; intro absurd; exfalso; revert absurd; decide
    · intro j hit
      have := readDestination nr ptr cap j hit
      left
      omega
  refine ⟨t,m.inside path.route,same,request,nr,?_,ptr,cap,?_,?_,?_,?_,buf.same path.mem⟩
  · rw [regs]; exact handle
  · rw [regs]; exact base
  · rw [regs]; exact handle
  · rw [regs]; exact input
  · rw [path.mem,flag,regs]; exact saved

theorem Opening.fromOpen (h : Opening root s a) (res : Resume r k n e s t 0x1a42) :
    Caller root t a ∧ Binary.Site body19ce t 0x1a44 ∧ Accum t [] := by
  have no : ∀ j, destinations s j → False := by
    intro j dest
    unfold destinations at dest
    rw [h.nr] at dest
    exact dest
  have after := (h.toCaller.resume res (fun j hit => (no j hit).elim)).1
  exact ⟨after,⟨res.ready,res.ip,wide,after.image.code body19ceFound⟩,
    accum_move h.buf res.frame (fun j hit => (no j hit).elim)⟩

theorem Opening.failureVia (h : Opening root s a) (m : Movement P) (tr : Traces)
    (denied : OnDenied P)
    (res : Resume r k n e s t 0x1a42) (neg : e.code r < 0) :
    ∃ u, P t u ∧ Output root u (false,ResultIO.failure "open" a.first.bytes (e.code r)) := by
  obtain ⟨c,site,empty⟩ := h.fromOpen res
  have err : (gpr t 0).msb = true := by
    cases sign : (gpr t 0).msb with
    | false =>
      have := BitVec.toInt_nonneg_of_msb_false sign
      rw [res.result] at this
      omega
    | true => rfl
  obtain ⟨b,path,regs⟩ := tr.denied site err
  have cb := c.same path.mem (by change gpr b 4 = _; rw [regs]; rfl) (by rw [regs]; rfl)
  have low := cb.low
  have len := cb.len
  obtain ⟨u,exitPath,out⟩ := denied ⟨path.ready,path.rip,wide,cb.image.code body1e7fFound⟩
    cb.room (by omega) (empty.same path.mem) cb.string (by omega)
  have saved := cb.error out
  have code : (gpr b 14).toInt = e.code r := by rw [regs]; exact res.result
  have zero : gpr b 15 = 0 := by
    rw [regs]
    exact (res.kept 15 (by decide) (by decide) (by decide) (by decide)).trans h.zero
  rw [code] at out
  refine ⟨u,m.join (m.inside path.route) exitPath,saved.saved,
    ⟨out.ready,out.rip,wide,saved.image.code body2000Found⟩,out.buf,?_⟩
  rw [dword,out.keep 15 (by decide),zero]
  rfl

theorem Opening.successVia (h : Opening root s a) (m : Movement P) (tr : Traces)
    (res : Resume r k n e s t 0x1a42) (fd : e.code r = 2) :
    ∃ u, P t u ∧ Reading root u a [] := by
  obtain ⟨c,site,empty⟩ := h.fromOpen res
  have value : gpr t 0 = 2 := BitVec.toInt_inj.mp (res.result.trans fd)
  obtain ⟨b,path,regs⟩ := tr.opened site (by rw [value]; rfl)
  have cb := c.same path.mem (by change gpr b 4 = _; rw [regs]; rfl) (by rw [regs]; rfl)
  obtain ⟨d,put⟩ := tr.save path.toSite (cb.image.write cb.area)
  obtain ⟨cd,saved,delta⟩ := cb.save put
  have one : gpr b 0 = 1 := by rw [regs]; rfl
  rw [one] at saved
  have loc := cb.location
  have low := cb.low
  have after : Accum d [] :=
    accum_move (empty.same path.mem) delta (by unfold SpanAt; intros; omega)
  obtain ⟨u,setup,ru⟩ := tr.first ⟨put.ready,put.rip,wide,cd.image.code body19ceFound⟩
  have cu := cd.same setup.mem (by change gpr u 4 = _; rw [ru]; rfl) (by rw [ru]; rfl)
  have handle : gpr u 14 = 2 := by rw [ru,put.regs,regs]; exact value
  have good : memLoad u.external (flag u) 64 = 1 := by rw [setup.mem,flag,ru]; exact saved
  obtain ⟨v,request,read⟩ := toRequest m tr setup.toSite cu (after.same setup.mem)
    (by rw [ru]; rfl) handle (by rw [ru]; rfl) good
  exact ⟨v,m.join (m.inside ((put.path path).join setup.route)) request,read⟩

theorem start (tr : Traces) (entry : Entry s f a) (dir : a.tool = .listDir) :
    ∃ t, Route s t ∧ Opening s t a :=
  startVia movement tr entry dir

theorem Opening.success (h : Opening root s a) (tr : Traces)
    (res : Resume r k n e s t 0x1a42) (fd : e.code r = 2) :
    ∃ u, Route t u ∧ Reading root u a [] :=
  h.successVia movement tr res fd

theorem Opening.failure (h : Opening root s a) (tr : Traces) (denied : Denied)
    (res : Resume r k n e s t 0x1a42) (neg : e.code r < 0) :
    ∃ u, Route t u ∧ Output root u (false,ResultIO.failure "open" a.first.bytes (e.code r)) :=
  h.failureVia movement tr (onDenied denied) res neg

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
