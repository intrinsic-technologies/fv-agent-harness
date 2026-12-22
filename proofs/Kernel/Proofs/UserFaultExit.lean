import Kernel.Proofs.UserFaultPush
import Kernel.Proofs.UserFaultPrepare
import Kernel.Proofs.UserFaultFlags
import Kernel.Proofs.UserInstrReplay

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open UserInstr (Post ReplayWith Controls Writable ramCpu)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

noncomputable def vectorEnd (s : BusCpu) (v : Fin 32) (d : Payload) : BusCpu :=
  {s with
    Debug_Single_Step_Trap_Detected := false
    Debug_Task_Switch_Trap_Detected := false
    Debug_Breakpoint_Trap_Detected := false
    Debug_Breakpoints_Matched := 0
    Committed_To_Task_Switch := false
    Default_Error_Code := 0
    CS := kcs
    SS := nullDataSegment s.SS
    CPL := 0
    Branch_Taken := true
    RIP := Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v
    RFLAGS := clearedFlags s.RFLAGS
    GPR := Vector.set s.GPR (gprIndex 4) d.sp
    external := d.stores s.external
    oracle := oracleSkip s.oracle (1472 + 336*d.count)
    traceEventsRev := List.replicate d.count ("isa.memory","store") ++
      (List.replicate 4 ("isa.memory","load") ++ s.traceEventsRev)}

def exceptionFrame (s : BusCpu) (info : Exception_Info) : Payload :=
  .ofState s (info.vector == 1) (savedFlags s info.vector) s.RIP
    (if withError info.vector then some (info.error_code.zeroExtend 64) else none)

noncomputable def faultExit (s : BusCpu) (lam : Bool) (info : Exception_Info)
    (hv : Hardware info.vector) : BusCpu :=
  completed (vectorEnd (prepared s lam info.vector info.linear_address)
    (index info.vector hv) (exceptionFrame s info))

noncomputable def int1Exit (s : BusCpu) (ip : Addr) : BusCpu :=
  vectorEnd s 1 (.ofState s true s.RFLAGS ip none)

variable {s t u : BusCpu} {m n : Ram} {es : List (String × String)}
variable {i : Fin 16}

theorem memory_ports {α : Type} (ch : String) (mk : UInt16 → Nat → UInt32 → α)
    (ne : ("isa.memory" == ch) = false) (prev : Nat) (xs : List (String × String))
    (kind : String) (k : Nat) :
    extractNewPortEvents ch mk prev (List.replicate k ("isa.memory",kind) ++ xs) =
      extractNewPortEvents ch mk prev xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,← ih]
    generalize List.replicate k ("isa.memory",kind) ++ xs = ys
    by_cases short : ys.length < prev
    · have a : ys.length + 1 - prev = 0 := by omega
      have b : ys.length - prev = 0 := by omega
      simp only [extractNewPortEvents,List.length_cons,a,b,List.take_zero]
    · have a : ys.length + 1 - prev = ys.length - prev + 1 := by omega
      simp only [extractNewPortEvents,List.length_cons,a,List.take_succ_cons,List.reverse_cons,
        List.filterMap_append,List.filterMap_cons,List.filterMap_nil,ne,Bool.false_eq_true,
        ↓reduceIte,List.append_nil]

theorem vector_post (v : Fin 32) (d : Payload) (post : Post i (ramCpu s) t)
    (user : t.CPL = 3) (mask : s.RFLAGS.extractLsb' 9 1 = 0) :
    Post i (ramCpu s) (vectorEnd t v d) := by
  have safe (p : Addr) (h : Writable i t p) : Writable i (vectorEnd t v d) p := by
    rcases h with slot | ⟨z,_⟩
    · exact .inl slot
    · omega
  have logs := d.logs t.external
  refine ⟨post.system,(masked t.RFLAGS).trans mask.symm,
    .inr ⟨rfl,.inr ⟨v,rfl⟩⟩,?_,?_,?_,logs.2.1.trans post.uart,?_⟩
  · exact (post.frame.mono (fun p hp h => hp (safe p h))).trans
      ((d.frame t.external).mono (fun _ hp h => hp (.inr ⟨rfl,h⟩)))
  · change extractNewPortEvents "platform.io_read" PortReadEvent.mk s.traceEventsRev.length
      (List.replicate d.count ("isa.memory","store") ++
       (List.replicate 4 ("isa.memory","load") ++ t.traceEventsRev)) = []
    rw [memory_ports _ _ (by decide),memory_ports _ _ (by decide)]
    exact post.reads
  · change extractNewPortEvents "platform.io_write" PortWriteEvent.mk s.traceEventsRev.length
      (List.replicate d.count ("isa.memory","store") ++
       (List.replicate 4 ("isa.memory","load") ++ t.traceEventsRev)) = []
    rw [memory_ports _ _ (by decide),memory_ports _ _ (by decide)]
    exact post.writes
  · intro x hx
    change x ∈ (d.stores t.external).storesRev at hx
    rw [logs.1,List.mem_append,List.mem_reverse] at hx
    rcases hx with own | old
    · exact .inr ⟨rfl,d.dest own⟩
    · exact safe _ (post.stores _ old)

theorem vector_controls (v : Fin 32) (d : Payload) (c : Controls s t) :
    Controls s (vectorEnd t v d) :=
  ⟨c.pat,c.deft,c.fixed,c.base,c.mask,c.vmx,
    fun p h => d.backed t.external p (c.backed p h),c.nmi⟩

theorem vector_replay (v : Fin 32) (d : Payload) (pair : ReplayWith es t u m n) :
    ReplayWith es (vectorEnd t v d) (vectorEnd u v d) m n := by
  have a := d.logs t.external
  have b := d.logs u.external
  refine ⟨?_,?_,a.2.1.trans (pair.uart.trans b.2.1.symm),?_,?_⟩
  · change List.replicate d.count ("isa.memory","store") ++
        (List.replicate 4 ("isa.memory","load") ++ u.traceEventsRev) =
      (List.replicate d.count ("isa.memory","store") ++
        (List.replicate 4 ("isa.memory","load") ++ t.traceEventsRev)) ++ es
    rw [pair.trace,List.append_assoc,List.append_assoc]
  · rw [← pair.cpu]
    rfl
  · change (d.stores t.external).storesRev = (d.stores u.external).storesRev
    rw [a.1,b.1,pair.stores]
  · have hf : Frame (fun p => peek m p = peek n p) u.external.ram t.external.ram := pair.bytes
    exact d.pair (u := u.external) (v := t.external) hf

theorem int1_post (ip : Addr) (post : Post i (ramCpu s) t)
    (user : t.CPL = 3) (mask : s.RFLAGS.extractLsb' 9 1 = 0) :
    Post i (ramCpu s) (int1Exit t ip) :=
  vector_post 1 _ post user mask

theorem int1_replay (ip : Addr) (pair : ReplayWith es t u m n) :
    ReplayWith es (int1Exit t ip) (int1Exit u ip) m n := by
  have h : Payload.ofState u true u.RFLAGS ip none =
      Payload.ofState t true t.RFLAGS ip none := by rw [← pair.cpu]; rfl
  unfold int1Exit
  rw [h]
  exact vector_replay _ _ pair

theorem fault_post (lam : Bool) (info : Exception_Info) (hv : Hardware info.vector)
    (post : Post i (ramCpu s) t) (user : t.CPL = 3) (mask : s.RFLAGS.extractLsb' 9 1 = 0) :
    Post i (ramCpu s) (faultExit t lam info hv) := by
  have h := vector_post (index info.vector hv) (exceptionFrame t info) post user mask
  exact ⟨h.system,h.masked,h.control,h.frame,h.reads,h.writes,h.uart,h.stores⟩

theorem fault_controls (lam : Bool) (info : Exception_Info) (hv : Hardware info.vector)
    (c : Controls s t) : Controls s (faultExit t lam info hv) :=
  ⟨c.pat,c.deft,c.fixed,c.base,c.mask,c.vmx,
    fun p h => (exceptionFrame t info).backed t.external p (c.backed p h),c.nmi⟩

theorem fault_replay (lam : Bool) (info : Exception_Info) (hv : Hardware info.vector)
    (pair : ReplayWith es t u m n) :
    ReplayWith es (faultExit t lam info hv) (faultExit u lam info hv) m n := by
  have eq : exceptionFrame u info = exceptionFrame t info := by rw [← pair.cpu]; rfl
  have h := vector_replay (index info.vector hv) (exceptionFrame t info) pair
  unfold faultExit
  rw [eq]
  refine ⟨h.trace,?_,h.uart,h.stores,h.bytes⟩
  rw [← pair.cpu]
  rfl

end Kernel.Proofs.Direct.UserFault
