import Harness.Proofs.Guarantees.WorkListOpen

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
open ToolsEffects (body19ce body19ceFound)

variable {root s t : CPU} {a : Tools.Action} {xs raw : Bytes} {ok : Bool}
  {P : CPU → CPU → Prop} {n k : Nat} {r : KernelRun} {e : ResultIO.Event} {names : List ResultIO.Entry}

theorem Reading.returned (h : Reading root s a xs) (res : Resume r k n e s t 0x1a8a) :
    Caller root t a ∧ Binary.Site body19ce t 0x1a8c ∧ Accum t xs ∧
    memLoad t.external (flag t) 64 = 1 := by
  have dest := readDestination h.nr h.ptr h.cap
  obtain ⟨ct,status⟩ := h.toCaller.resume res dest
  exact ⟨ct,⟨res.ready,res.ip,wide,ct.image.code body19ceFound⟩,
    accum_move h.buf res.frame (fun j hit => (dest j hit).1),status.trans h.status⟩

theorem Reading.moreVia (h : Reading root s a xs) (m : Movement P) (tr : Traces) (batch : OnBatch P)
    (res : Resume r k n e s t 0x1a8a) (pos : 0 < e.code r)
    (records : Records raw names) (count : e.code r = raw.length) (small : raw.length ≤ 4096)
    (data : Resident t.external 0x100040350 raw) :
    ∃ u, P t u ∧ Reading root u a (xs ++ names.flatMap ResultIO.listEntry) := by
  obtain ⟨ct,site,buf,status⟩ := h.returned res
  have good : 0 < (gpr t 0).toInt := by rw [res.result]; exact pos
  have sign := BitVec.msb_eq_false_iff_two_mul_lt.mpr (BitVec.toInt_pos_iff.mp (Int.le_of_lt good))
  have nz : gpr t 0 ≠ 0 := by
    intro eq
    rw [eq] at good
    exact (Int.lt_irrefl 0) good
  have len : gpr t 0 = Controller.word raw.length := by
    apply BitVec.eq_of_toInt_eq
    rw [res.result,count,BitVec.toInt_eq_toNat_of_lt (by rw [Controller.natWord (by omega)]; omega),
      Controller.natWord (by omega)]
  obtain ⟨b,path,rb⟩ := tr.entries site sign nz
  have cb := ct.same path.mem (by change gpr b 4 = _; rw [rb]; rfl) (by rw [rb]; rfl)
  have base : gpr b 13 = 0x10000c000 := by
    rw [rb]
    exact (res.kept 13 (by decide) (by decide) (by decide) (by decide)).trans h.base
  have handle : gpr b 14 = 2 := by
    rw [rb]
    exact (res.kept 14 (by decide) (by decide) (by decide) (by decide)).trans h.handle
  have input : gpr b 15 = 0x100040350 := by
    rw [rb]
    exact (res.kept 15 (by decide) (by decide) (by decide) (by decide)).trans h.input
  obtain ⟨d,body,atD,acc,delta,keep⟩ := batch path.toSite cb.room (buf.same path.mem)
    records (by omega) small (by rw [path.mem]; exact data) (by rw [rb]; rfl)
    (by rw [rb]; exact len) base input
  obtain ⟨cd,flagD⟩ := cb.library delta (keep 4 (by decide)) (keep 5 (by decide))
  obtain ⟨u,again,ru⟩ := tr.again atD
  have cu := cd.same again.mem (by change gpr u 4 = _; rw [ru]; rfl) (by rw [ru]; rfl)
  have flagU : memLoad u.external (flag u) 64 = 1 := by
    have saved : memLoad b.external (flag b) 64 = 1 := by rw [path.mem,flag,rb]; exact status
    rw [again.mem,flag,ru]
    exact flagD.trans saved
  obtain ⟨v,request,read⟩ := toRequest m tr again.toSite cu (acc.same again.mem)
    (by rw [ru]; exact (keep 13 (by decide)).trans base)
    (by rw [ru]; exact (keep 14 (by decide)).trans handle)
    (by rw [ru]; exact (keep 15 (by decide)).trans input) flagU
  exact ⟨v,m.join (m.join (m.inside path.route) body) (m.join (m.inside again.route) request),read⟩

theorem toClose (m : Movement P) (tr : Traces) (site : Binary.Site body19ce s 0x1b05) (h : Caller root s a)
    (handle : gpr s 14 = 2) (status : memLoad s.external (flag s) 64 = (if ok then 1 else 0))
    (buf : if ok then Accum s xs else Assembled s xs) :
    ∃ t, P s t ∧ Closing root t a ok xs := by
  obtain ⟨t,path,regs⟩ := tr.close site
  have same := h.same path.mem (by change gpr t 4 = _; rw [regs]; rfl) (by rw [regs]; rfl)
  have nr : gpr t 0 = 5 := by rw [regs]; rfl
  have request : Request t 0x1b17 := by
    refine ⟨path.ready,same.image,path.rip,by decide,by rw [nr]; decide,?_,?_⟩
    · rw [nr]; intro absurd; exfalso; revert absurd; decide
    · intro j hit
      unfold destinations at hit
      rw [nr] at hit
      exact False.elim hit
  refine ⟨t,m.inside path.route,same,request,nr,?_,?_,?_⟩
  · rw [regs]; exact handle
  · rw [path.mem,flag,regs]; exact status
  · cases ok
    · exact Assembled.same buf path.mem
    · exact Accum.same buf path.mem

theorem Reading.eofVia (h : Reading root s a xs) (m : Movement P) (tr : Traces)
    (res : Resume r k n e s t 0x1a8a) (zero : e.code r = 0) :
    ∃ u, P t u ∧ Closing root u a true xs := by
  obtain ⟨ct,site,buf,status⟩ := h.returned res
  have val : gpr t 0 = 0 := BitVec.eq_of_toInt_eq (res.result.trans zero)
  obtain ⟨b,path,rb⟩ := tr.eof site val
  have cb := ct.same path.mem (by change gpr b 4 = _; rw [rb]; rfl) (by rw [rb]; rfl)
  have handle : gpr b 14 = 2 := by
    rw [rb]
    exact (res.kept 14 (by decide) (by decide) (by decide) (by decide)).trans h.handle
  obtain ⟨u,request,close⟩ := toClose m (ok := true) (xs := xs) tr path.toSite cb handle
    (by rw [path.mem,flag,rb]; exact status) (buf.same path.mem)
  exact ⟨u,m.join (m.inside path.route) request,close⟩

theorem Reading.failedVia (h : Reading root s a xs) (m : Movement P) (tr : Traces)
    (failed : OnFailed P)
    (res : Resume r k n e s t 0x1a8a) (neg : e.code r < 0) :
    ∃ u, P t u ∧ Closing root u a false
      (xs ++ ResultIO.failure "getdents64" a.first.bytes (e.code r)) := by
  obtain ⟨ct,site,buf,_⟩ := h.returned res
  have err : (gpr t 0).msb = true := by
    cases sign : (gpr t 0).msb with
    | false =>
      have := BitVec.toInt_nonneg_of_msb_false sign
      rw [res.result] at this
      omega
    | true => rfl
  obtain ⟨b,path,rb⟩ := tr.failed site err
  have cb := ct.same path.mem (by change gpr b 4 = _; rw [rb]; rfl) (by rw [rb]; rfl)
  have low := cb.low
  have len := cb.len
  obtain ⟨d,exitPath,ret⟩ := failed path.toSite cb.room (by omega) (buf.same path.mem) cb.string (by omega)
  have code : (gpr b 12).toInt = e.code r := by rw [rb]; exact res.result
  rw [code] at ret
  have cd := cb.error ret
  obtain ⟨u,v,clear,ru,put⟩ := tr.clear ⟨ret.ready,ret.rip,wide,cd.image.code body19ceFound⟩
    (cd.image.write cd.area)
  have cu := cd.same clear.mem (by change gpr u 4 = _; rw [ru]; rfl) (by rw [ru]; rfl)
  have fl : flag d = flag u := by rw [flag,flag,ru]; rfl
  rw [fl] at put
  obtain ⟨cv,saved,delta⟩ := cu.save put
  have loc := cu.location
  have lowU := cu.low
  have after : Assembled v (xs ++ ResultIO.failure "getdents64" a.first.bytes (e.code r)) :=
    assembled_move (ret.buf.same clear.mem) delta (by unfold SpanAt; intros; omega)
  have handle : gpr v 14 = 2 := by
    rw [put.regs,ru]
    have handleB : gpr b 14 = 2 := by
      rw [rb]
      exact (res.kept 14 (by decide) (by decide) (by decide) (by decide)).trans h.handle
    exact (ret.keep 14 (by decide)).trans handleB
  obtain ⟨z,request,close⟩ := toClose m (ok := false)
    (xs := xs ++ ResultIO.failure "getdents64" a.first.bytes (e.code r)) tr
    ⟨put.ready,put.rip,wide,cv.image.code body19ceFound⟩ cv handle saved after
  exact ⟨z,m.join (m.join (m.inside path.route) exitPath)
    (m.join (m.inside (put.path clear)) request),close⟩

theorem Closing.doneVia (h : Closing root s a ok xs) (closed : OnClosed P)
    (res : Resume r k n e s t 0x1b17) :
    ∃ u, P t u ∧ Output root u
      (ok, if ok && xs.isEmpty then literal "(empty directory)" else xs) := by
  have no : ∀ j, destinations s j → False := by
    intro j dest
    unfold destinations at dest
    rw [h.nr] at dest
    exact dest
  obtain ⟨ct,saved⟩ := h.toCaller.resume res (fun j hit => (no j hit).elim)
  have buf : if ok then Accum t xs else Assembled t xs := by
    cases ok
    · exact assembled_move h.buf res.frame (fun j hit => (no j hit).elim)
    · exact accum_move h.buf res.frame (fun j hit => (no j hit).elim)
  obtain ⟨u,route,out⟩ := closed (ok := ok) (xs := xs)
    ⟨res.ready,res.ip,wide,ct.image.code body19ceFound⟩ ct.room ct.space ct.bp
    (saved.trans h.status) buf
  exact ⟨u,route,out.earlier ct.saved⟩

theorem Reading.more (h : Reading root s a xs) (tr : Traces) (batch : Batch)
    (res : Resume r k n e s t 0x1a8a) (pos : 0 < e.code r)
    (records : Records raw names) (count : e.code r = raw.length) (small : raw.length ≤ 4096)
    (data : Resident t.external 0x100040350 raw) :
    ∃ u, Route t u ∧ Reading root u a (xs ++ names.flatMap ResultIO.listEntry) :=
  h.moreVia movement tr batch res pos records count small data

theorem Reading.eof (h : Reading root s a xs) (tr : Traces)
    (res : Resume r k n e s t 0x1a8a) (zero : e.code r = 0) :
    ∃ u, Route t u ∧ Closing root u a true xs :=
  h.eofVia movement tr res zero

theorem Reading.failed (h : Reading root s a xs) (tr : Traces) (failed : Failed)
    (res : Resume r k n e s t 0x1a8a) (neg : e.code r < 0) :
    ∃ u, Route t u ∧ Closing root u a false
      (xs ++ ResultIO.failure "getdents64" a.first.bytes (e.code r)) :=
  h.failedVia movement tr (onFailed failed) res neg

theorem Closing.done (h : Closing root s a ok xs) (closed : Closed)
    (res : Resume r k n e s t 0x1b17) :
    ∃ u, Route t u ∧ Output root u
      (ok, if ok && xs.isEmpty then literal "(empty directory)" else xs) :=
  h.doneVia (P := Route) closed res

theorem steps (tr : Traces) (batch : Batch) (denied : Denied) (failed : Failed)
    (closed : Closed) : Steps where
  start := start tr
  denied h := h.failure tr denied
  first h := h.success tr
  more h := h.more tr batch
  eof h := h.eof tr
  failed h := h.failed tr failed
  done h := h.done closed

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
