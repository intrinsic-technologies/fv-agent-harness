import Harness.Proofs.PollNicOps
import Harness.Proofs.SysPoll
import Harness.Proofs.RoleAuthority

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (cmp64Imm8Step cmpMem64Step load32LowStep store32ImmStep)
open _root_.JobChannel.HTTPS.Agent.Low.Trap (mov64Imm32Step)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp p q : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

open IoBytes

variable {who : Fin 16} {buf : Word} {entry n : Nat}

variable {i start : Nat} {tmo : Word} {values : Nat → BitVec 32}
open Sched (M)

theorem PollTables.authority {m m' : Ram} (h : PollTables m m') : SameAuthority m m' := by
  intro t
  have off (n : Nat) (le : n ≤ 712) :
      memLoad m' (Roles.procAddr t + num n) 32 = memLoad m (Roles.procAddr t + num n) 32 := by
    have := procOffset t n (by omega)
    have := Dispatch.procAddr_val t
    unfold num
    exact h.field t (by omega) (by omega) (.inl (by omega))
  exact ⟨off 704 (by decide),off 708 (by decide),off 712 (by decide)⟩

def pollUserAt (buf : Word) (i : Nat) := pollAt (Transfer.userAt (Transfer.homeOf 0) buf) i

def PollObservation (r : KernelRun) (entry l : Nat) (root buf : Word) (i : Nat) (value : BitVec 32) :=
  if memLoad (M r entry) (pollUserAt buf i) 32 = 0x400 then
    ∃ k u rx tx, entry ≤ k ∧ u ≤ l ∧ Reached r k root 0x20877c ∧
      reg (stage r k) 12 = num i ∧ PollSamples r k u root rx tx ∧
      value = pollNetBits r rx tx (memLoad (M r entry) (pollUserAt buf i + 4) 16)
  else value = pollUser (M r entry) 0 buf i

theorem PollObservation.later {u : Nat} {v : BitVec 32}
    (h : PollObservation r entry l root buf i v) (le : l ≤ u) :
    PollObservation r entry u root buf i v := by
  unfold PollObservation at *
  split
  · rename_i yes
    rw [ite_eq_left yes] at h
    obtain ⟨j,t,rx,tx,lt,hi,cert⟩ := h
    exact ⟨j,t,rx,tx,lt,Nat.le_trans hi le,cert⟩
  · rename_i no
    rw [ite_eq_right no] at h
    exact h

def PollObservations (r : KernelRun) (entry l : Nat) (root buf : Word) (n : Nat)
    (values : Nat → BitVec 32) :=
  ∀ i < n, PollObservation r entry l root buf i (values i)

private theorem extendPrefix {next : Nat → BitVec 32}
    (pre : PollPrefixWith r k l root sp 0 n i values) (eq : ∀ j < i, values j = next j) :
    PollPrefixWith r k l root sp 0 n i next := by
  refine ⟨pre.dest,pre.ptr,pre.bp,pre.proc,pre.index,pre.size,?_,pre.flow,pre.fields,?_⟩
  · rw [pre.ready,pollFoldEq eq]
  · intro j lt; rw [pre.results j lt,eq j lt]

private theorem pollNetEntry (o : Ordinary r) (env : NicSys.Runtime r root)
    (pre : PollPrefixWith r k l root sp 0 n i values) (lt : i < n) (cap : n ≤ 32)
    (input : StackCopy.InputArray r entry k sp buf 0 (n*8))
    (live : LiveTables (M r k)) (links : PollLinks (M r entry))
    (same : PollTables (M r entry) (M r k)) (allowed : canNet (M r entry) 0 ≠ 0)
    (saved : Contains (M r k) (sp+264) (num n))
    (room : Space (M r k) sp 12) (deep : NicSys.Room (sp-8)) (before : entry ≤ k) :
    ∃ u v, PollOne r l u root v ∧ PollObservation r entry u root buf i v := by
  have pc := pre.dest
  rw [ite_eq_right (Nat.ne_of_lt lt)] at pc
  have atI := pollRecord_eq pre.bp pre.index (by omega)
  have eq := pollTables_of_stack pre.flow input.area.lo
  have cur := input.area.move pre.flow
  have slot : Cell (M r l) (pollRecord (stage r l)) := by
    rw [atI]; exact (cur.part (8*i) 8 (by omega) (a := pollAt sp i) rfl).cell
  have fdEq : memLoad (M r l) (pollRecord (stage r l)) 32 =
      memLoad (M r entry) (pollUserAt buf i) 32 := by
    rw [atI]
    have fields := pre.fields i lt 0 32 (by decide)
    change memLoad _ (_ + 0#64) 32 = memLoad _ (_ + 0#64) 32 at fields
    rw [BitVec.add_zero] at fields
    exact fields.trans (pollFdEq input i lt)
  have evEq : memLoad (M r l) (pollRecord (stage r l)+4) 16 =
      memLoad (M r entry) (pollUserAt buf i+4) 16 := by
    rw [atI]; exact (pre.fields i lt 4 16 (by decide)).trans (pollFields input i lt 4 16 (by decide))
  by_cases net : memLoad (M r entry) (pollUserAt buf i) 32 = 0x400
  · have bound := input.area.hi
    have addr : (sp+264).toNat = sp.toNat + 264 :=
      by
        rw [BitVec.toNat_add,show (264 : Word).toNat = 264 from rfl,Nat.mod_eq_of_lt (by omega)]
    have top := flowContains pre.flow saved (fun j hj hit => by
      have := saved.hi
      have := small_add (a := sp+264) (i := j) (by omega)
      unfold PollStack StackPart RangeMask at hit
      omega)
    have permission : memLoad (M r l) 0x20d4d0 32 ≠ 0 := by
      change canNet (M r l) 0 ≠ 0
      rw [(PollTables.authority eq 0).1,(PollTables.authority same 0).1]
      exact allowed
    obtain ⟨u,rx,tx,times,res⟩ := pollOne_net o env pc slot (fdEq.trans net) pre.proc permission
      (live.flow pre.flow) pre.ptr (pollBase pre.bp) pre.size top (by omega) (pre.flow.cell room.fst) deep
    refine ⟨u,_,res,?_⟩
    unfold PollObservation
    rw [ite_eq_left net]
    exact ⟨l,u,rx,tx,Nat.le_trans before pre.flow.order,Nat.le_refl _,pc,pre.index,times,
      congrArg (pollNetBits r rx tx) evEq⟩
  · obtain ⟨u,res⟩ := pollOne o pc pre.proc slot (live.flow pre.flow) (eq.links (same.links links))
      (fun hit => False.elim (net (fdEq.symm.trans hit)))
    refine ⟨u,_,res,?_⟩
    unfold PollObservation
    rw [ite_eq_right net,eq.value,same.value,fdEq,evEq]
    rfl

theorem sysPoll_scan_net (o : Ordinary r) (env : NicSys.Runtime r root)
    (pre : PollInitial r start k root sp buf tmo 0 n)
    (cap : n ≤ 32) (input : StackCopy.InputArray r entry k sp buf 0 (n*8))
    (same : PollTables (M r entry) (M r k))
    (live : LiveTables (M r k)) (links : PollLinks (M r entry))
    (allowed : canNet (M r entry) 0 ≠ 0)
    (saved : 0 < n → Contains (M r k) (sp+264) (num n))
    (room : Space (M r k) sp 12) (deep : NicSys.Room (sp-8)) (before : entry ≤ k) :
    ∃ l values, PollScannedWith r entry k l root sp buf 0 n values ∧
      PollObservations r entry l root buf n values := by
  have pc := pre.dest
  by_cases zero : n = 0
  · subst n
    exact ⟨k,fun _ => 0,⟨pc,pre.ptr,pre.bp,pre.proc,pre.ready,
      ⟨fun _ bad => by omega,fun _ bad => by omega⟩,.refl⟩,fun _ bad => by omega⟩
  rw [ite_eq_right zero] at pc
  have pos := Nat.pos_of_ne_zero zero
  have bp : reg (stage r k) 5 + 0xfffffffffffffeb0 = sp := by
    rw [pre.bp,BitVec.add_assoc]; exact BitVec.add_zero _
  have walk (i : Nat) (le : i ≤ n) : ∃ l values, PollPrefixWith r k l root sp 0 n i values ∧
      PollObservations r entry l root buf i values := by
    induction i with
    | zero =>
      exact ⟨k,fun _ => 0,⟨by rw [ite_eq_right (Nat.ne_of_lt pos)]; exact pc,pre.ptr,bp,pre.proc,
        pre.active pos,pre.size,pre.ready,.refl,fun _ _ _ _ _ => rfl,fun _ bad => by omega⟩,
        fun _ bad => by omega⟩
    | succ i ih =>
      obtain ⟨l,vs,prefixDone,cert⟩ := ih (by omega)
      obtain ⟨u,v,result,obs⟩ := pollNetEntry o env prefixDone le cap input live links same allowed
        (saved pos) room deep before
      let next := fun j => if j = i then v else vs j
      have eq (j : Nat) (lt : j < i) : vs j = next j := (ite_eq_right (Nat.ne_of_lt lt)).symm
      have chosen : PollOne r l u root (next i) := by unfold next; rw [ite_eq_left rfl]; exact result
      refine ⟨u+6,next,pollCommitOne o (extendPrefix prefixDone eq) le cap input.area chosen,?_⟩
      intro j lt
      by_cases here : j = i
      · subst j
        unfold next
        rw [ite_eq_left rfl]
        exact obs.later (by omega)
      · rw [←eq j (by omega)]
        exact (cert j (by omega)).later (Nat.le_trans result.flow.order (Nat.le_add_right _ _))
  obtain ⟨l,vs,out,observed⟩ := walk n (Nat.le_refl _)
  have dest := out.dest
  rw [ite_eq_left rfl] at dest
  exact ⟨l,vs,⟨dest,out.ptr,pollBase out.bp,out.proc,out.ready,⟨fun j lt off bits le =>
    (out.fields j lt off bits le).trans (pollFields input j lt off bits le),out.results⟩,out.flow⟩,observed⟩

def PollNetResult (r : KernelRun) (k u : Nat) (root ret buf : Word) (n : Nat) :=
  ∃ start j values, PollResultWith r k u root ret buf 0 n (clockSample r) start j values ∧
    PollObservations r k u root buf n values

theorem sysPoll_net (o : Ordinary r) (env : NicSys.Runtime r root) (a : Entering r k root 0x208680 ret 6)
    (di : reg (stage r k) 7 = Roles.procAddr 0) (si : reg (stage r k) 6 = buf)
    (cnt : reg (stage r k) 2 = num n) (cap : n ≤ 32)
    (room : Space (M r k) (pollSp r k) 12) (deep : NicSys.Room (pollSp r k-8))
    (area : StackCopy.LocalBuffer (M r k) (pollSp r k) 296)
    (live : LiveTables (M r k)) (links : PollLinks (M r k))
    (access : PollAccess r k root 0 buf n) (clock : ClockReady r k)
    (allowed : canNet (M r k) 0 ≠ 0) :
    ∃ u, PollNetResult r k u root ret buf n := by
  have localArea := area.part 0 (n*8) (by omega) (a := pollSp r k) (BitVec.add_zero _)
  have input : ∃ start, PollInput r k start root ret buf 0 n := by
    by_cases zero : n = 0
    · exact sysPoll_input_zero o a di si cnt zero cap room localArea
    obtain ⟨_,ctx⟩ := access.resolve_left zero
    exact sysPoll_input o a di si cnt (Nat.pos_of_ne_zero zero) cap room ctx localArea
  obtain ⟨start,inp⟩ := input
  obtain ⟨l,values,st,observed⟩ := sysPoll_stage_with (Goal := fun u vs => PollObservations r k u root buf n vs)
    o a clock inp room area cap live links (by
      intro m u init saved copied same tables refs avail before
      exact sysPoll_scan_net o env init cap copied same tables refs allowed saved avail deep before)
  obtain ⟨j,u,le,res⟩ := sysPoll_finish_with o a clock inp st room area cap live access
  exact ⟨u,start,j,values,res,fun i lt => (observed i lt).later le⟩

theorem PollNetResult.preserves (res : PollNetResult r k l root ret buf n)
    (conf : GlobalConfinement (M r k)) : GlobalConfinement (M r l) := by
  obtain ⟨_,_,_,out,_⟩ := res
  exact ⟨out.tables.confined conf.1,(PollTables.authority out.tables).preserve conf.2⟩

theorem PollNetResult.step (res : PollNetResult r k l root ret buf n)
    (access : PollAccess r k root 0 buf n) (t : Nat) (le : k ≤ t) (lt : t < l)
    (conf : GlobalConfinement (M r t)) : NoIssue r t ∧ GlobalConfinement (M r (t+1)) := by
  obtain ⟨_,_,_,out,_⟩ := res
  obtain ⟨quiet,tables,_⟩ := out.preserves access t le lt
  exact ⟨quiet,tables.confined conf.1,(PollTables.authority tables).preserve conf.2⟩

end JobChannel.HTTPS.Agent.Low
