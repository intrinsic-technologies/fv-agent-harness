import Kernel.Proofs.UserInstrVectorMove
import Kernel.Proofs.UserInstrDoubleShift
import X86Proofs.Instructions.Pinsrw.Operation
import X86Proofs.Instructions.Pextrw.Operation
import X86Proofs.Instructions.Shufp.Operation

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

def Sim (P : Prefix.PM Unit) (A : Fx.Action Unit) : Prop :=
  ∀ t, P.run t = some (A.run t)

section sim
variable {P1 P2 : Prefix.PM Unit} {A1 A2 : Fx.Action Unit}

theorem simLift (a : Fx.Action Unit) : Sim (Runtime.liftTotal a) a := fun _ => rfl

theorem simTotalBind {α : Type} (a : Fx.Action α) {f : α → Prefix.PM Unit}
    {g : α → Fx.Action Unit} (h : ∀ x, Sim (f x) (g x)) :
    Sim (Runtime.liftTotal a >>= f) (a >>= g) := by
  intro t
  cases hr : a.run t with
  | mk r t' =>
    cases r with
    | ok v =>
      rw [partialSpecM_liftTotal_bind_run _ _ hr,specM_bind_run _ _ hr]
      exact h v t'
    | error e =>
      rw [partialSpecM_bind_run_error _ _
          (show (Runtime.liftTotal a).run t = some (.error e,t') from congrArg some hr),
        specM_bind_run_error _ _ hr]

theorem simUD {f : Unit → Prefix.PM Unit} :
    Sim (liftM (Report_Invalid_Opcode (α := Unit)) >>= f)
      (liftM (Report_Invalid_Opcode (α := Unit))) := fun _ => rfl

theorem simNM {f : Unit → Prefix.PM Unit} :
    Sim (liftM (Report_Not_Available_Exception (α := Unit)) >>= f)
      (liftM (Report_Not_Available_Exception (α := Unit))) := fun _ => rfl

theorem simEmptyBind {α : Type} (e : Except (Runtime.Error Empty) α)
    {f : α → Prefix.PM Unit} {g : α → Fx.Action Unit} (h : ∀ x, Sim (f x) (g x)) :
    Sim (liftM e >>= f) (liftM e >>= g) := by
  intro t
  cases e with
  | ok v =>
    rw [partialSpecM_bind_run _ _ (partialSpecM_liftM_run_of_ok rfl t),
      specM_bind_run _ _ (liftM_run_of_ok rfl t)]
    exact h v t
  | error err => rfl

theorem simZeroBind {f : Runtime.Bits 16 → Prefix.PM Unit} {g : Runtime.Bits 16 → Fx.Action Unit}
    (h : ∀ x, Sim (f x) (g x)) :
    Sim (Std.Bits.Zero 16 >>= f) (Std.Bits.Zero 16 >>= g) :=
  fun t => h 0 t

theorem simIte (p : Prop) [Decidable p] (h1 : Sim P1 A1) (h2 : Sim P2 A2) :
    Sim (if p then P1 else P2) (if p then A1 else A2) := by
  by_cases hp : p
  · rw [ite_eq_left hp,ite_eq_left hp]
    exact h1
  · rw [ite_eq_right hp,ite_eq_right hp]
    exact h2

theorem simPartialBind {α : Type} {op : Runtime.PartialResult Empty α} {v : α}
    (hop : op = pure v) {f : α → Prefix.PM Unit} {A : Fx.Action Unit} (h : Sim (f v) A) :
    Sim (liftM op >>= f) A := by
  intro t
  rw [partialSpecM_bind_run _ _ (partialResult_lift_run hop t)]
  exact h t

theorem simEA (a : Fx.Action Prefix.AddressResult) {f : Prefix.AddressResult → Prefix.PM Unit}
    {G : Addr → Segment → Addr → Bool → Bool → Fx.Action Unit}
    (h : ∀ o sg nx rp bs, Sim (f (o,sg,nx,rp,bs)) (G o sg nx rp bs)) :
    Sim (Runtime.liftTotal a >>= f) (a >>= fun x => G x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  simTotalBind a fun x => h x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

end sim

local macro "sim_run" : tactic => `(tactic| repeat (first
  | apply simUD
  | apply simNM
  | (apply simEA; intro _ _ _ _ _)
  | (apply simTotalBind; intro _)
  | (apply simEmptyBind; intro _)
  | (apply simZeroBind; intro _)
  | apply simIte
  | apply simLift))

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

def PSel (_op : Opcode i s true c ip x n j keep) (k : Nat) (act : Prefix.PM Unit) : Prop :=
  (∀ z, Prefix.Variant i s z →
    (decoder true ip c).run (afterFetches z n) = act.run (afterFetches z k)) → PathReplay i s

section psel
variable {op : Opcode i s true c ip x n j keep}

theorem PSel.ofSim {P : Prefix.PM Unit} {A : Fx.Action Unit} (sim : Sim P A)
    (cont : Selected op k A) : PSel op k P :=
  fun decode => cont fun z v => (decode z v).trans (sim _)

theorem PSel.total {a : Fx.Action Unit} (cont : Selected op k a) :
    PSel op k (Runtime.liftTotal a) :=
  PSel.ofSim (simLift a) cont

theorem PSel.dispatch {act : Prefix.PM Unit}
    (run : ∀ z, Prefix.Variant i s z →
      (decoder true ip c).run (afterFetches z n) = act.run (afterFetches z j))
    (cont : PSel op j act) : PathReplay i s := cont run

theorem PSel.add (amount : Int) {f : Addr → Prefix.PM Unit}
    (cont : PSel op k (f (BitVec.add ip (BitVec.ofInt 64 amount)))) :
    PSel op k (liftM (Std.Bits.Add_int (n := 64) ip amount) >>= f) := by
  intro decode
  apply cont
  intro z v
  rw [decode z v]
  exact partialSpecM_bind_run _ _ (partialSpecM_liftM_run_of_ok rfl _)

theorem PSel.modRM (read : Fx.ModByte i s ip j k b) {f : BitVec 8 → Prefix.PM Unit}
    (cont : PSel op k (f b)) :
    PSel op j (Runtime.liftTotal (Mem_Fetch (BitVec.add ip 1#64) 8) >>= f) := by
  intro decode
  apply cont
  intro z v
  rw [decode z v]
  exact partialSpecM_liftTotal_bind_run _ _ (read z v)

theorem PSel.step {α : Type} {a : Fx.Action α} {f : α → Prefix.PM Unit} (value : α)
    (run : ∀ z, Prefix.Variant i s z →
      a.run (afterFetches z k) = (.ok value,afterFetches z k))
    (cont : PSel op k (f value)) : PSel op k (Runtime.liftTotal a >>= f) := by
  intro decode
  apply cont
  intro z v
  rw [decode z v]
  exact partialSpecM_liftTotal_bind_run _ _ (run z v)

theorem PSel.mode (d : DecoderState inst i s) {f : Bool → Prefix.PM Unit}
    (cont : PSel op k (f true)) : PSel op k (Runtime.liftTotal In_64Bit_Mode >>= f) :=
  PSel.step true (fun _ v => d.mode.after v k) cont

theorem PSel.lift {α : Type} {act : Except (Runtime.Error Empty) α} {v : α}
    {f : α → Prefix.PM Unit} (eq : act = .ok v) (cont : PSel op k (f v)) :
    PSel op k (liftM act >>= f) := by
  intro decode
  apply cont
  intro z w
  rw [decode z w]
  exact partialSpecM_bind_run _ _ (partialSpecM_liftM_run_of_ok eq _)

theorem PSel.unit {act : Prefix.PM Unit} (cont : PSel op k act) :
    PSel op k (act >>= fun _ => pure ()) := by
  intro decode
  apply cont
  intro z v
  rw [decode z v]
  exact partialSpecM_bind_pure_unit_run act _

theorem PSel.branch (d : DecoderState inst i s) (p : Prop) [Decidable p]
    {jp : Unit → Prefix.PM Unit} (cont : PSel op k (jp ())) :
    PSel op k (if p then (liftM (Report_Invalid_Opcode (α := Unit)) >>= fun r => jp r)
      else jp ()) := by
  split
  · intro decode
    exact op.locked d k fun z v => (decode z v).trans rfl
  · exact cont

end psel

section forms
variable {op : Opcode i s true c ip x n j keep}

theorem selFetch (d : DecoderState inst i s) (p : Addr) {f : BitVec 8 → Fx.Action Unit}
    (cont : ∀ v l, Selected op l (f v)) : Selected op k (Mem_Fetch p 8 >>= f) := by
  obtain ⟨r,l,err,run⟩ := d.fetch (n := k) p 8 (.inl rfl)
  cases r with
  | error e =>
    intro decode
    exact op.fetchError d l (err e rfl) fun z v =>
      (decode z v).trans (congrArg some (specM_bind_run_error _ _ (run z v)))
  | ok w =>
    intro decode
    exact cont w l fun z v => (decode z v).trans (congrArg some (specM_bind_run _ _ (run z v)))

omit inst in
theorem setsLift {α : Type} {a : Except (Runtime.Error Empty) α} {v : α} {target : Addr}
    {g : α → Fx.Action Unit} (h : a = .ok v) (cont : Fx.Sets target (g v)) :
    Fx.Sets target (liftM a >>= g) := by
  intro s hs
  obtain ⟨a',r,t,p,pc,run⟩ := cont s hs
  exact ⟨a',r,t,p,pc,fun z => (specM_bind_run _ _ (liftM_run_of_ok h _)).trans (run z)⟩

theorem selAddressImm (d : DecoderState inst i s) {m : BitVec 2} {rm : BitVec 3} (hm : m ≠ 3)
    {f : Prefix.AddressResult → Fx.Action Unit}
    (cont : ∀ off seg next rip rsp l, Canonical (BitVec.add next 1#64) →
      (seg = effSegment c s.DS ∨ seg = effSegment c s.SS) →
      Selected op l (f (off,seg,next,rip,rsp))) :
    Selected op k (Effective_Address c.address_size c m rm 1 (BitVec.add ip 2#64) >>= f) := by
  intro decode
  obtain ⟨r,l,fail,ok,run⟩ := d.address op.legacy k (BitVec.add ip 2#64) m rm 1 hm
  cases r with
  | error e =>
    obtain ⟨info,rfl,vec⟩ := fail e rfl
    refine (FullReplay.fault d.ready l info (vec.imp_right Or.inl) ?_).path
    intro z v
    apply op.error v
    rw [decode z v]
    exact congrArg some (specM_bind_run_error _ f (run z v))
  | ok val =>
    obtain ⟨off,seg,next,rip,rsp⟩ := val
    obtain ⟨which,adv⟩ := ok off seg next rip rsp rfl
    apply cont off seg next rip rsp l (DoubleShift.immCanonical (op.low d) adv) which
    intro z v
    exact (decode z v).trans (congrArg some (specM_bind_run _ f (run z v)))

end forms

set_option hygiene false in
local macro "imm_reg_tail" : tactic => `(tactic| (
  refine fun decode => Fx.Sets.replay ?_ op d
    (DoubleShift.immCanonical (op.low d) DoubleShift.atModRM) _ decode))

theorem psPinsrwMmxGpr (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (reg rm : BitVec 3) :
    PSel op k (Instructions.PINSRW_MMXq_GPR32_IMMb (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.PINSRW_MMXq_GPR32_IMMb
  apply PSel.ofSim
  · sim_run
    refine simPartialBind (pinsrw_mmx_operation 32 (.inr rfl) _ _ _) ?_
    sim_run
  · refine Selected.mmx _ fun _ => ?_
    refine vmGpr d _ 32 (by decide) (by decide) fun _ => ?_
    refine selFetch d _ fun _ _ => ?_
    repeat apply Selected.branch d
    apply Selected.cr0 d
    apply Selected.checkPending d
    imm_reg_tail
    apply Fx.Sets.setTOP
    refine setsLift rfl ?_
    refine (Fx.Sets.next _).thenUniform fun _ => ?_
    refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
    exact Fx.Uniform.tagZero

theorem psPinsrwMmxMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    PSel op k (Instructions.PINSRW_MMXq_MEMw_IMMb (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.PINSRW_MMXq_MEMw_IMMb
  apply PSel.ofSim
  · sim_run
    refine simPartialBind (pinsrw_mmx_operation 16 (.inl rfl) _ _ _) ?_
    sim_run
  · refine selAddressImm d hm (fun _ _ next _ _ _ canon which => ?_)
    refine Selected.mmx _ fun _ => ?_
    refine selFetch d _ fun _ _ => ?_
    apply Selected.lift rfl
    refine Selected.relative d extra which (fun _ _ hs => ?_)
    repeat apply Selected.branch d
    apply Selected.cr0 d
    apply Selected.checkPending d
    intro decode
    refine Fx.Selected.read (op := op) (N := 16) decode d hs (by unfold UserAccess.Width; decide)
      canon fun _ => ?_
    apply Fx.Sets.setTOP
    refine setsLift rfl ?_
    refine (Fx.Sets.next _).thenUniform fun _ => ?_
    refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
    exact Fx.Uniform.tagZero

theorem psPinsrwXmmGpr (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (reg rm : BitVec 3) :
    PSel op k (Instructions.PINSRW_XMMdq_GPR32_IMMb (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.PINSRW_XMMdq_GPR32_IMMb
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  apply PSel.ofSim
  · sim_run
    refine simPartialBind (pinsrw_operation 32 (.inr rfl) _ _ _) ?_
    sim_run
  · refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
    refine vmGpr d _ 32 (by decide) (by decide) fun _ => ?_
    refine selFetch d _ fun _ _ => ?_
    repeat apply Selected.branch d
    apply Selected.cr4 d
    apply Selected.cr0 d
    imm_reg_tail
    refine setsLift rfl ?_
    refine (Fx.Sets.next _).thenUniform fun _ => ?_
    exact Fx.Uniform.writeXMM _ _

theorem psPinsrwXmmMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    PSel op k (Instructions.PINSRW_XMMdq_MEMw_IMMb (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.PINSRW_XMMdq_MEMw_IMMb
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  apply PSel.ofSim
  · sim_run
    refine simPartialBind (pinsrw_operation 16 (.inl rfl) _ _ _) ?_
    sim_run
  · refine selAddressImm d hm (fun _ _ next _ _ _ canon which => ?_)
    refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
    refine selFetch d _ fun _ _ => ?_
    apply Selected.lift rfl
    refine Selected.relative d extra which (fun _ _ hs => ?_)
    repeat apply Selected.branch d
    apply Selected.cr4 d
    apply Selected.cr0 d
    intro decode
    refine Fx.Selected.read (op := op) (N := 16) decode d hs (by unfold UserAccess.Width; decide)
      canon fun _ => ?_
    refine setsLift rfl ?_
    refine (Fx.Sets.next _).thenUniform fun _ => ?_
    exact Fx.Uniform.writeXMM _ _

theorem psPextrwMmx (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (reg rm : BitVec 3) :
    PSel op k (Instructions.PEXTRW_GPR32_MMXq_IMMb (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.PEXTRW_GPR32_MMXq_IMMb
  apply PSel.ofSim
  · sim_run
    refine simPartialBind (pextrw_mmx_operation _ _) ?_
    sim_run
  · refine Selected.mmx _ fun _ => ?_
    refine selFetch d _ fun _ _ => ?_
    repeat apply Selected.branch d
    apply Selected.cr0 d
    apply Selected.checkPending d
    imm_reg_tail
    apply Fx.Sets.setTOP
    refine setsLift rfl ?_
    refine (Fx.Sets.next _).thenUniform fun _ => ?_
    refine Fx.Uniform.bind (vmWriteGPR _ 32 (by decide) _) fun _ => ?_
    exact Fx.Uniform.tagZero

theorem psPextrwXmm (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    PSel op k (Instructions.PEXTRW_GPR32_XMMdq_IMMb (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.PEXTRW_GPR32_XMMdq_IMMb
  apply PSel.ofSim
  · sim_run
    refine simPartialBind (pextrw_operation _ _) ?_
    sim_run
  · apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
    refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
    refine selFetch d _ fun _ _ => ?_
    repeat apply Selected.branch d
    apply Selected.cr4 d
    apply Selected.cr0 d
    imm_reg_tail
    refine setsLift rfl ?_
    refine (Fx.Sets.next _).thenUniform fun _ => ?_
    exact vmWriteGPR _ 32 (by decide) _

theorem psShufpsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    PSel op k (Instructions.SHUFPS_XMMps_XMMps_IMMb (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.SHUFPS_XMMps_XMMps_IMMb
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  apply PSel.ofSim
  · sim_run
    refine simPartialBind (shufps_operation _ _ _) ?_
    sim_run
  · refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
    apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
    refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
    refine selFetch d _ fun _ _ => ?_
    repeat apply Selected.branch d
    apply Selected.cr4 d
    apply Selected.cr0 d
    imm_reg_tail
    refine setsLift rfl ?_
    refine (Fx.Sets.next _).thenUniform fun _ => ?_
    exact Fx.Uniform.writeXMM _ _

theorem psShufpdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    PSel op k (Instructions.SHUFPD_XMMpd_XMMpd_IMMb (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.SHUFPD_XMMpd_XMMpd_IMMb
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  apply PSel.ofSim
  · sim_run
    refine simPartialBind (shufpd_operation _ _ _) ?_
    sim_run
  · refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
    apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
    refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
    refine selFetch d _ fun _ _ => ?_
    repeat apply Selected.branch d
    apply Selected.cr4 d
    apply Selected.cr0 d
    imm_reg_tail
    refine setsLift rfl ?_
    refine (Fx.Sets.next _).thenUniform fun _ => ?_
    exact Fx.Uniform.writeXMM _ _

theorem psShufpsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    PSel op k (Instructions.SHUFPS_XMMps_MEMps_IMMb (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.SHUFPS_XMMps_MEMps_IMMb
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  apply PSel.ofSim
  · sim_run
    refine simPartialBind (shufps_operation _ _ _) ?_
    sim_run
  · refine selAddressImm d hm (fun _ _ next _ _ _ canon which => ?_)
    refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
    refine selFetch d _ fun _ _ => ?_
    apply Selected.lift rfl
    refine Selected.relative d extra which (fun _ _ hs => ?_)
    repeat apply Selected.branch d
    apply Selected.cr4 d
    apply Selected.cr0 d
    intro decode
    refine Fx.Selected.read (op := op) (N := 128) decode d hs (by unfold UserAccess.Width; decide)
      canon fun _ => ?_
    refine setsLift rfl ?_
    refine (Fx.Sets.next _).thenUniform fun _ => ?_
    exact Fx.Uniform.writeXMM _ _

theorem psShufpdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    PSel op k (Instructions.SHUFPD_XMMpd_MEMpd_IMMb (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.SHUFPD_XMMpd_MEMpd_IMMb
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  apply PSel.ofSim
  · sim_run
    refine simPartialBind (shufpd_operation _ _ _) ?_
    sim_run
  · refine selAddressImm d hm (fun _ _ next _ _ _ canon which => ?_)
    refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
    refine selFetch d _ fun _ _ => ?_
    apply Selected.lift rfl
    refine Selected.relative d extra which (fun _ _ hs => ?_)
    repeat apply Selected.branch d
    apply Selected.cr4 d
    apply Selected.cr0 d
    intro decode
    refine Fx.Selected.read (op := op) (N := 128) decode d hs (by unfold UserAccess.Width; decide)
      canon fun _ => ?_
    refine setsLift rfl ?_
    refine (Fx.Sets.next _).thenUniform fun _ => ?_
    exact Fx.Uniform.writeXMM _ _

end Kernel.Proofs.Direct.UserInstr.FxMove
