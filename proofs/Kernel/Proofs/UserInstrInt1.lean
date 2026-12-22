import Kernel.Proofs.UserInstrLive
import Kernel.Proofs.UserFaultDeliver

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool}

def int1Arg (s : BusCpu) (n : Nat) (ip : Addr) : BusCpu :=
  {finishDecoded false (afterFetches s n) with Next_IP := ip}

noncomputable def int1Landing (s : BusCpu) (n : Nat) (ip : Addr) : BusCpu :=
  UserFault.int1Exit (int1Arg s n ip) ip

set_option maxHeartbeats 1300000 in
theorem FullReady.int1 (h : FullReady s) (lma : s.IA32_EFER.LMA = 1) (n : Nat) (ip : Addr) :
    FullExit i s (.ok ()) (int1Landing s n ip) := by
  have u := h.ready.post (i := i) n
  have start : Post i (ramCpu s) (int1Arg s n ip) :=
    ⟨u.system,rfl,.inl h.ready.user,fun _ _ => rfl,u.reads,u.writes,h.ready.uart,u.stores⟩
  have post := UserFault.int1_post ip start h.ready.user h.masked
  have ctrl : Controls s (int1Arg s n ip) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩
  have control : Controls s (int1Landing s n ip) :=
    UserFault.vector_controls 1 (.ofState (int1Arg s n ip) true s.RFLAGS ip none) ctrl
  have kernel : (int1Landing s n ip).CPL ≠ 3 := by change (0 : Int) ≠ 3; decide
  have flat : FlatCode64 (int1Landing s n ip).CS := kcs_flat
  have debug : RetainDebug s (int1Arg s n ip) :=
    ⟨id,id,fun f => f.transfer rfl,fun _ => id,id,id,id,id,
      fun a => a.transfer rfl rfl rfl rfl,fun _ => id,id,id⟩
  exact ⟨⟨.ok post (in64BitMode_of_flatCode64 flat lma) (fun _ => rfl)
      (fun bad => (kernel bad).elim) control,fun _ bad => (kernel bad).elim⟩,fun _ =>
    ⟨rfl,h.ready.active,rfl,rfl,h.segments.transfer rfl rfl rfl rfl,
      fun bad => (kernel bad).elim,fun _ => .int1 n ip rfl,debug.trans (.int1Exit _ ip) (fun _ => h.ready.user)⟩,
    fun _ bad => (kernel bad).elim⟩

set_option maxHeartbeats 1100000 in
private theorem finishVector (t : BusCpu) (d : UserFault.Payload) :
    finishDecoded false (UserFault.vectorEnd t 1 d) =
      UserFault.vectorEnd (finishDecoded false t) 1 d := rfl

private theorem finishInterrupt (t : BusCpu) (ip : Addr) :
    finishDecoded false (UserFault.int1Exit t ip) =
      UserFault.int1Exit (finishDecoded false t) ip := by
  have payload : UserFault.Payload.ofState t true t.RFLAGS ip none =
      UserFault.Payload.ofState (finishDecoded false t) true (finishDecoded false t).RFLAGS ip none := rfl
  unfold UserFault.int1Exit
  rw [finishVector,payload]

private theorem completeF1 (s : BusCpu) (j : Nat) (ip : Addr) :
    finishDecoded false (UserFault.int1Exit {afterFetches s j with Next_IP := ip} ip) =
      int1Landing s j ip := by
  have arg : finishDecoded false {afterFetches s j with Next_IP := ip} = int1Arg s j ip := rfl
  rw [finishInterrupt,arg]
  rfl

variable [inst : Bindings]

private theorem decodeF1 (s : BusCpu) (ip : Addr) (c : Instruction_Context)
    (m : In64BitMode s) (f : DecoderFeatures s) :
    (Decode_Legacy_0_Opcode_F1 ip c).run s =
      (Instructions.INT1 (BitVec.add ip 1#64) c).run s := by
  unfold Decode_Legacy_0_Opcode_F1
  decoder_select s m f [] (show Select_Legacy_0_Opcode_F1 c true 0 = .ok 1 from rfl)
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

private theorem dispatchF1 (op : Opcode i s false c ip 0xF1 n j keep)
    (m : In64BitMode (afterFetches z j)) (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((Decode_Legacy_0_Opcode_F1 ip c).run (afterFetches z j)) := by
  change (Decode_Legacy_0 ip c).run (afterFetches z n) = _
  unfold Decode_Legacy_0
  rw [ite_eq_right (fun a => Bool.false_ne_true (op.legacy.1.1.2.1.symm.trans a))]
  rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v)]
  rw [partialSpecM_liftTotal_bind_run _ _ m]
  rfl

private theorem rawF1 (h : UserFault.Ready inst i s) (n : Nat) (ip : Addr)
    (unlocked : c.lock_prefix_present = false) :
    (Instructions.INT1 ip c).run (afterFetches s n) =
      (.ok (),UserFault.int1Exit {afterFetches s n with Next_IP := ip} ip) := by
  unfold Instructions.INT1 Instructions.Operations.INT1
  simp only [unlocked,Bool.false_eq_true,↓reduceIte]
  spec_bind_rfl
  spec_bind_rfl
  exact UserFault.int1 (h.fetched n ip) ip

theorem Opcode.int1 (op : Opcode i s false c ip 0xF1 n j keep)
    (d : DecoderState inst i s) : FullReplay i s := by
  have clear := op.clearNonString d (by simp [scanPreservesRepeat])
  subst keep
  have decoded (z : BusCpu) (v : Prefix.Variant i s z) :
      (decoder false ip c).run (afterFetches z n) =
      some ((Instructions.INT1 (BitVec.add ip 1#64) c).run (afterFetches z j)) := by
    have m := d.mode.after v j
    rw [dispatchF1 op m v,decodeF1 _ _ _ m (features d.hardware.machine.env _)]
  cases lock : c.lock_prefix_present with
  | true =>
    apply op.ud d.ready
    intro z v
    rw [decoded z v]
    unfold Instructions.INT1
    rw [lock]
    rfl
  | false =>
    let a := BitVec.add ip 1#64
    have execute (z : BusCpu) (v : Prefix.Variant i s z) (r : UserFault.Ready inst i z) :
        Fetch_And_Execute.run z = some (.ok (),int1Landing z j a) := by
      have done := op.ok (t := UserFault.int1Exit {afterFetches z j with Next_IP := a} a)
        v ((decoded z v).trans (congrArg some (rawF1 r j a lock)))
      rw [completeF1] at done
      exact done
    refine ⟨.ok (),_,execute s (.self i s) d.delivery,d.ready.int1 d.mode.lma j a,?_⟩
    intro st m es eq support
    have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
    have ready := d.delivery.perturb st m es eq support
    have pair : ReplayWith es (int1Arg s j a) (int1Arg (perturb s st m es) j a)
        s.external.ram m := ⟨rfl,rfl,rfl,rfl,fun _ same => same⟩
    exact ⟨_,execute _ v ready,UserFault.int1_replay a pair,(d.ready.variant v).int1 d.mode.lma j a⟩

end Kernel.Proofs.Direct.UserInstr
