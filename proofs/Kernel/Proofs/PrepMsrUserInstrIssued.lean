import Kernel.Proofs.PrepMsrUserInstrReturn
import Kernel.Proofs.UserInstrPaths

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {i : Fin 16} {s : BusCpu} {c : Instruction_Context} {ip : Addr}
  {x : BitVec 8} {n j : Nat} {keep : Bool}

def SystemOp.issued (s : BusCpu) (j : Nat) (ip : Addr) :=
  {afterFetches s j with Next_IP := BitVec.add ip 1#64}

theorem FullReady.issuedGP (h : FullReady s) (j : Nat) (ip : Addr) :
    PathExit i s (.error (SystemOp.denial false)) (SystemOp.issued s j ip) := by
  have u := h.ready
  have base := u.post (i := i) j
  have post : Post i (ramCpu s) (SystemOp.issued s j ip) :=
    ⟨base.system,rfl,.inl u.user,fun _ _ => rfl,base.reads,base.writes,u.uart,by
      change ∀ x ∈ s.external.storesRev, _
      rw [u.stores]
      intro x hx
      contradiction⟩
  have ok := u.codeOK j
  have debug : RetainDebug s (SystemOp.issued s j ip) := by
    apply RetainDebug.fixed
    all_goals rfl
  exact ⟨⟨.fault ⟨GP_Exception,0,0⟩ (by decide) (by intro bad; contradiction)
      u.active u.stack u.descriptor post u.user ⟨rfl,ok.flat,ok.stack,ok.code,ok.data⟩
      u.concurrent ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩,
      fun _ _ => ⟨u.code.code,u.code.data⟩⟩,fun bad => by contradiction,
    fun _ => ⟨rfl,u.active,rfl,rfl,h.segments.transfer rfl rfl rfl rfl,debug⟩⟩

variable [inst : Bindings]

theorem Opcode.issuedGP (op : Opcode i s true c ip x n j keep) (h : FullReady s)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder true ip c).run (afterFetches z n) =
        some (.error (SystemOp.denial false),SystemOp.issued z j ip)) : PathReplay i s := by
  refine ⟨_,_,op.error (.self i s) (run s (.self i s)),h.issuedGP j ip,?_⟩
  intro st m es eq _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  exact ⟨_,op.error v (run _ v),⟨rfl,rfl,rfl,rfl,fun _ same => same⟩,(h.variant v).issuedGP j ip⟩

theorem Opcode.sysret (op : Opcode i s true c ip 0x07 n j keep) (h : FullReady s)
    (mode : Prefix.Mode s) (sce : s.IA32_EFER.SCE = 1) : PathReplay i s := by
  have run (z : BusCpu) (v : Prefix.Variant i s z) :
      (decoder true ip c).run (afterFetches z n) =
        some (if c.lock_prefix_present then (.error Prefix.ud,afterFetches z j)
              else (.error (SystemOp.denial false),SystemOp.issued z j ip)) := by
    have rex := op.legacy.1.1.2.1
    have md := mode.after v j
    have efer : (afterFetches z j).IA32_EFER.SCE = 1 := by
      obtain ⟨_,_,_,_,rfl⟩ := v
      exact sce
    change (Decode_Legacy_1 ip c).run (afterFetches z n) = _
    unfold Decode_Legacy_1
    rw [ite_eq_right (fun a => Bool.false_ne_true (rex.symm.trans a))]
    rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v),partialSpecM_liftTotal_bind_run _ _ md]
    exact congrArg some (SystemOp.sysret ip c md efer (h.variant v).ready.user)
  cases lock : c.lock_prefix_present with
  | true =>
    apply FullReplay.path
    apply op.ud h
    intro z v
    rw [run z v,lock]
    rfl
  | false =>
    apply op.issuedGP h
    intro z v
    rw [run z v,lock]
    rfl

end Kernel.Proofs.Direct.UserInstr
