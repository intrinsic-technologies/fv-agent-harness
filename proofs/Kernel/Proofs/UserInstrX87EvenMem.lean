import Kernel.Proofs.UserInstrX87EvenConvert
import Kernel.Proofs.FxStateUserInstrAddress
import Kernel.Proofs.FxStateUserInstrWait
import Kernel.Proofs.UserInstrMemory
import Kernel.Proofs.UserAccessChain
import Kernel.Proofs.PrepCopySimdAddress

namespace Kernel.Proofs.Direct.UserInstr.Fx.X87Even
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

theorem tryCatchOk {α : Type} (a : Action α) (h : Prefix.Error → Action α)
    {s t : BusCpu} {v : α} (run : a.run s = (.ok v,t)) :
    (tryCatch a h).run s = (.ok v,t) :=
  specM_tryCatch_run a h run

theorem tryCatchError {α : Type} (a : Action α) (h : Prefix.Error → Action α)
    {s t : BusCpu} {e : Prefix.Error} (run : a.run s = (.error e,t)) :
    (tryCatch a h).run s = (h e).run t := by
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at *
  rw [run]

theorem tryCatchBind {α β : Type} (m : Action α) (rest : α → Action β)
    (h : Prefix.Error → Action β) {s t : BusCpu} {v : α} (run : m.run s = (.ok v,t)) :
    (tryCatch (m >>= rest) h).run s = (tryCatch (rest v) h).run t := by
  have e : (m >>= rest).run s = (rest v).run t := specM_bind_run _ _ run
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at *
  rw [e]

structure Handler (h : Prefix.Error → Action Unit) (saved : BitVec 16) : Prop where
  rethrow : ∀ e, (∀ t, (h e).run t = (.error e,t)) ∨
    (∀ t, (h e).run t = (.error e,{t with FP87_Status := saved}))
  data : ∀ e, UserAccess.DataFault e → ∀ t,
    (h e).run t = (.error e,{t with FP87_Status := saved})

theorem Preserves.status {s t : BusCpu} (p : Preserves s t) (g : BitVec 16) :
    Preserves s {t with FP87_Status := g} := by
  refine ⟨?_,p.next,p.flags,p.mxcsr⟩
  have eq : assign s {t with FP87_Status := g} = {assign s t with FP87_Status := g} := rfl
  rw [eq,p.regs]

theorem Sets.handled {ip : Addr} {m : Action Unit} {h : Prefix.Error → Action Unit}
    {saved : BitVec 16} (body : Sets ip m) (hh : Handler h saved) :
    Sets ip (tryCatch m h) := by
  intro s hs
  obtain ⟨a,r,t,post,pc,run⟩ := body s hs
  cases post with
  | @done x t p =>
    exact ⟨a,_,_,.done x p,pc,fun z => tryCatchOk _ _ (run z)⟩
  | @failed e t cause p =>
    rcases hh.rethrow e with same | restore
    · exact ⟨a,_,_,.failed cause p,fun _ eq => by contradiction,
        fun z => (tryCatchError _ _ (run z)).trans (same _)⟩
    · refine ⟨a,_,_,.failed cause (Preserves.status p saved),fun _ eq => by contradiction,?_⟩
      intro z
      rw [tryCatchError _ _ (run z),restore]
      rfl
  | @simd t p =>
    rcases hh.rethrow xm with same | restore
    · exact ⟨a,_,_,.simd p,fun _ eq => by contradiction,
        fun z => (tryCatchError _ _ (run z)).trans (same _)⟩
    · refine ⟨a,_,_,.simd (Preserves.status p saved),fun _ eq => by contradiction,?_⟩
      intro z
      rw [tryCatchError _ _ (run z),restore]
      rfl

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x : BitVec 8} {keep : Bool}

def At (_op : Opcode i s false c ip x n j keep) (f : BusCpu → BusCpu) (act : Action Unit) :
    Prop :=
  (∀ z, Prefix.Variant i s z →
    (decoder false ip c).run (afterFetches z n) = some (act.run (f z))) → PathReplay i s

variable {op : Opcode i s false c ip x n j keep}

theorem At.address (d : DecoderState inst i s) {m : BitVec 2} {rm : BitVec 3} (hm : m ≠ 3)
    {g : Prefix.AddressResult → Action Unit}
    (cont : ∀ off seg next rip rsp l, Canonical next →
      (seg = effSegment c s.DS ∨ seg = effSegment c s.SS) →
      At op (afterFetches · l) (g (off,seg,next,rip,rsp))) :
    At op (afterFetches · k)
      (Effective_Address c.address_size c m rm 1 (BitVec.add ip 2#64) >>= g) := by
  intro decode
  obtain ⟨r,l,fail,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) m rm 1 hm
  cases r with
  | error e =>
    obtain ⟨info,rfl,vec⟩ := fail e rfl
    refine (FullReplay.fault d.ready l info (vec.imp_right Or.inl) ?_).path
    intro z v
    apply op.error v
    rw [decode z v]
    exact congrArg some (specM_bind_run_error _ g (run z v))
  | ok val =>
    obtain ⟨off,seg,next,rip,rsp⟩ := val
    obtain ⟨which,p,bound,adv⟩ := ok off seg next rip rsp rfl
    have canon : Canonical next := by
      rw [adv]
      change Canonical (ip + BitVec.ofNat 64 2 + BitVec.ofNat 64 p)
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact Canonical.next (op.low d) (by omega)
    apply cont off seg next rip rsp l canon which
    intro z v
    exact (decode z v).trans (congrArg some (specM_bind_run _ g (run z v)))

theorem At.relative (d : DecoderState inst i s) (extra : OperandState s)
    {seg : Segment} {off next : Addr}
    (which : seg = effSegment c s.DS ∨ seg = effSegment c s.SS)
    {rip : Bool} {g : Addr → Action Unit}
    (cont : ∀ a pa, UserAccess.SegmentOK seg a pa → At op (afterFetches · k) (g a)) :
    At op (afterFetches · k)
      (liftM (Handle_RIP_Relative_Address c.address_size rip off next) >>= g) := by
  have good : ∃ a, Handle_RIP_Relative_Address c.address_size rip off next = .ok a := by
    rcases op.legacy.address with sz|sz <;> rw [sz]
    · exact ⟨_,handleRIPRelativeAddress32_run rip off next⟩
    · exact ⟨_,handleRIPRelativeAddress64_run rip off next⟩
  obtain ⟨a,rel⟩ := good
  obtain ⟨pa,hs⟩ := extra.segment d op.legacy which a
  intro decode
  apply cont a pa hs
  intro z v
  exact (decode z v).trans
    (congrArg some (specM_bind_run _ g (liftM_run_of_ok rel (afterFetches z k))))

theorem At.lock (d : DecoderState inst i s) {g : PUnit → Action Unit} {rest : Action Unit}
    (cont : At op (afterFetches · k) rest) :
    At op (afterFetches · k)
      (if c.lock_prefix_present = true then liftM Report_Invalid_Opcode >>= g else rest) := by
  intro decode
  cases lock : c.lock_prefix_present
  · apply cont
    intro z v
    rw [decode z v]
    simp only [lock,Bool.false_eq_true,↓reduceIte]
  · refine op.locked d k ?_
    intro z v
    rw [decode z v]
    simp only [lock,↓reduceIte]
    rfl

theorem At.enabled (d : DecoderState inst i s) {g : Bool → PUnit → Action Unit}
    {rest : Action Unit} (cont : At op (afterFetches · k) rest) :
    At op (afterFetches · k) (FP87.Is_Enabled >>= fun e =>
      if (!e) = true then liftM Report_Not_Available_Exception >>= g e else rest) := by
  have ok (z : BusCpu) (v : Prefix.Variant i s z) :
      Prelude.CR0.SSEEnabled (afterFetches z k).CR0 := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    change Prelude.CR0.SSEEnabled s.CR0
    rw [d.hardware.machine.cr0]
    exact ⟨rfl,rfl⟩
  intro decode
  apply cont
  intro z v
  rw [decode z v]
  apply congrArg some
  refine (specM_bind_run _ _ (isEnabled_run (ok z v))).trans ?_
  rfl

theorem At.pending (d : DecoderState inst i s) {g : PUnit → Action Unit}
    (cont : At op (afterFetches · k) (g ())) :
    At op (afterFetches · k)
      (FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions >>= g) := by
  intro decode
  by_cases es : fswES s.FP87_Status = 0
  · apply cont
    intro z v
    rw [decode z v]
    apply congrArg some
    have ok : fswES (afterFetches z k).FP87_Status = 0 := by
      obtain ⟨_,_,_,_,rfl⟩ := v
      exact es
    exact specM_bind_run _ _ (checkPending_run _ ok)
  · let t := afterFetches s k
    refine fault_replay (err := mf) op d.ready t (noData t) false (.refl _) id
      (noData_confined i t) (.trap ⟨MF_Exception,0,0⟩ (by decide)) ?_
    intro z v
    rw [decode z v]
    apply congrArg some
    obtain ⟨st,b,ev,_,rfl⟩ := v
    exact specM_bind_run_error _ _ (Kernel.Proofs.Direct.UserInstr.Fx.pending (afterFetches (perturb s st b ev) k)
      d.hardware.machine.cr0 es)

theorem At.get {f : BusCpu → BusCpu} {g : BusCpu → Action Unit}
    (same : ∀ z, Prefix.Variant i s z → g (f z) = g (f s))
    (cont : At op f (g (f s))) : At op f (get >>= g) := by
  intro decode
  apply cont
  intro z v
  rw [decode z v,← same z v]
  rfl

def Pre (pre : Action F80_Type) : Prop :=
  ∃ (val : BusCpu → F80_Type) (fsw : BusCpu → BitVec 16),
    (∀ t, pre.run t = (.ok (val t),{t with FP87_Status := fsw t})) ∧
    (∀ t z, val (overlay t z) = val t) ∧ (∀ t z, fsw (overlay t z) = fsw t)

theorem At.tryRead (d : DecoderState inst i s) {seg : Segment} {a pa : Addr} {N : Nat}
    (hs : UserAccess.SegmentOK seg a pa) (w : UserAccess.Width N)
    {pre : Action F80_Type} (hpre : Pre pre)
    {h : Prefix.Error → Action Unit} (hh : Handler h (afterFetches s k).FP87_Status)
    {target : Addr} (can : Canonical target)
    {body : F80_Type → BitVec N → Action Unit}
    (post : ∀ x v, Sets target (tryCatch (body x v) h)) :
    At op (afterFetches · k) (tryCatch (pre >>= fun x =>
      Logical_Mem_Read seg a N .Memory_Read .Normal_Alignment false >>= body x) h) := by
  obtain ⟨val,fsw,run,sval,sfsw⟩ := hpre
  intro decode
  let base := afterFetches s k
  let move : BusCpu → BusCpu := fun t => {t with FP87_Status := fsw base}
  have source : UserAccess.AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  have acc : UserAccess.AccessState inst i (move base) := (source.after k).transfer rfl rfl
  have vary (z : BusCpu) (v : Prefix.Variant i s z) :
      Prefix.Variant i (move base) (move (afterFetches z k)) :=
    UserAccess.variantMap (UserAccess.variantAfter v k) move rfl (fun _ _ _ => rfl)
  have first (z : BusCpu) (v : Prefix.Variant i s z) :
      pre.run (afterFetches z k) = (.ok (val base),move (afterFetches z k)) := by
    rw [run]
    obtain ⟨st,b,ev,_,rfl⟩ := v
    have e1 : val (afterFetches (perturb s st b ev) k) = val base := sval base (perturb s st b ev)
    have e2 : fsw (afterFetches (perturb s st b ev) k) = fsw base := sfsw base (perturb s st b ev)
    rw [e1,e2]
  rcases UserAccess.read acc.hardware acc.holes acc.backed hs w .Normal_Alignment .Memory_Read
      (.inl rfl) false (by simp) (by simp) with ⟨e,err,bad⟩|⟨value,ok⟩
  · let u := Regs.linear s s.Next_IP s.RFLAGS
    let eff : MemEffect := ⟨(afterFetches (afterFetches s k) 1).oracle,[],[]⟩
    refine (op.memoryFault d u (.refl _) eff (by intro _ hx; cases hx) err ?_).path
    intro z v
    rw [decode z v]
    apply congrArg some
    rw [tryCatchError _ _ ((specM_bind_run _ _ (first z v)).trans
      (specM_bind_run_error _ _ (bad _ (vary z v)))),hh.data e err]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · let u := dataAccess (move base) "load"
    refine (post (val base) value).afterRead op d u ⟨u.oracle,["load"],[]⟩ (.refl _) id
      (noData_confined i u) can ?_
    intro z v
    rw [decode z v]
    apply congrArg some
    rw [tryCatchBind _ _ _ (first z v),tryCatchBind _ _ _ (ok _ (vary z v))]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

end Kernel.Proofs.Direct.UserInstr.Fx.X87Even
