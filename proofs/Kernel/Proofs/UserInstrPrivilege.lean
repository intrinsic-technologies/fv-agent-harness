import Kernel.Proofs.UserInstrSyscall
import Kernel.Proofs.UserInstrPaths
import X86Proofs.Step.Decode.Legacy0OpcodeF4
import X86Proofs.Step.Wrapper

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {s z : BusCpu} {i : Fin 16} {c : Instruction_Context} {ip : Addr}
  {esc keep : Bool} {n j : Nat} {x : BitVec 8}

def gp0 : Prefix.Error := .raised (.Exception_Info ⟨GP_Exception,0,0⟩)

def denied (s : BusCpu) (ip : Addr) (shadow : Bool) : BusCpu :=
  {s with Next_IP := ip, Event_Blocked := {s.Event_Blocked with STI_BLOCKING := shadow}}

private theorem denied_exit (h : FullReady s) (j : Nat) (ip : Addr) (shadow : Bool) :
    PathExit i s (.error gp0) (denied (afterFetches s j) ip shadow) := by
  let u := denied (afterFetches s j) ip shadow
  have start := h.ready.post (i := i) j
  have post : Post i (ramCpu s) u :=
    ⟨start.system,rfl,.inl h.ready.user,fun _ _ => rfl,start.reads,start.writes,
      h.ready.uart,start.stores⟩
  have cs := h.ready.codeOK j
  refine ⟨⟨.fault ⟨GP_Exception,0,0⟩ (by decide) (fun bad => by contradiction)
    h.ready.active h.ready.stack h.ready.descriptor post h.ready.user
    ⟨rfl,cs.flat,cs.stack,cs.code,cs.data⟩ h.ready.concurrent
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩,fun _ _ =>
    ⟨h.ready.code.code,h.ready.code.data⟩⟩,fun bad => by contradiction,fun _ => ?_⟩
  exact ⟨rfl,h.ready.active,rfl,rfl,h.segments.transfer rfl rfl rfl rfl,
    ⟨id,id,fun h => h.transfer rfl,fun _ => id,id,id,id,id,
      fun a => a.transfer rfl rfl rfl rfl,fun _ => id,id,id⟩⟩

private theorem cli_denied (h : FullReady s) (mode : Prefix.Mode s)
    (vir : Prelude.CR4.VirtualInterruptsDisabled s.CR4)
    (lock : c.lock_prefix_present = false) (a : Addr) :
    (Instructions.CLI a c).run s = (.error gp0,denied s a false) := by
  let t := {s with Next_IP := a}
  have pe : (CR0.PE : Prefix.SM Runtime.Bit).run t = (.ok 1,t) := by
    rw [cr0PE_run,show t.CR0.extractLsb' 0 1 = 1 from mode.paging.pe]
  have iopl : RFLAGS.IOPL.run t = (.ok 0,t) := by
    rw [← show t.RFLAGS.extractLsb' 12 2 = 0 from h.fields.iopl]
    rfl
  have user : t.CPL = 3 := h.ready.user
  have clean : denied s a false = t := by
    unfold denied
    rw [← h.fields.sti]
  rw [clean]
  unfold Instructions.CLI Instructions.Operations.CLI
  simp only [lock,Bool.false_eq_true,↓reduceIte]
  spec_bind_rfl
  spec_bind_with pe
  spec_bind_with iopl
  spec_bind_with (get_run t)
  rw [user]
  spec_bind_with (inVMEMode_run t vir)
  spec_bind_with (inPVIMode_run t vir)
  rfl

private theorem sti_denied (h : FullReady s) (mode : Prefix.Mode s)
    (vir : Prelude.CR4.VirtualInterruptsDisabled s.CR4)
    (lock : c.lock_prefix_present = false) (a : Addr) :
    (Instructions.STI a c).run s = (.error gp0,denied s a true) := by
  let t := {s with Next_IP := a}
  let u := denied s a true
  have mask : RFLAGS.IF.run t = (.ok 0,t) := by
    rw [← show t.RFLAGS.extractLsb' 9 1 = 0 from h.masked]
    rfl
  have iopl : RFLAGS.IOPL.run u = (.ok 0,u) := by
    rw [← show u.RFLAGS.extractLsb' 12 2 = 0 from h.fields.iopl]
    rfl
  have user : u.CPL = 3 := h.ready.user
  unfold Instructions.STI Instructions.Operations.STI
  simp only [lock,Bool.false_eq_true,↓reduceIte]
  spec_bind_rfl
  spec_bind_with mask
  spec_bind_with (show (Event_Blocked.setSTI_BLOCKING true).run t = (.ok (),u) from rfl)
  spec_bind_with (currentMode_run u mode.paging mode.lma)
  spec_bind_with iopl
  spec_bind_with (get_run u)
  rw [user]
  spec_bind_with (inPVIMode_run u vir)
  rfl

private theorem clts_denied (h : FullReady s) (mode : Prefix.Mode s)
    (lock : c.lock_prefix_present = false) (a : Addr) :
    (Instructions.CLTS a c).run s = (.error gp0,s) := by
  unfold Instructions.CLTS
  simp only [lock,Bool.false_eq_true,↓reduceIte]
  spec_bind_with (currentMode_run s mode.paging mode.lma)
  spec_bind_with (get_run s)
  rw [h.ready.user]
  rfl

private theorem hlt_denied (h : FullReady s) (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (lock : c.lock_prefix_present = false) (a : Addr) :
    (Instructions.HLT a c).run s = (.error gp0,s) := by
  unfold Instructions.HLT
  simp only [lock,Bool.false_eq_true,↓reduceIte]
  spec_bind_with (get_run s)
  rw [vm]
  spec_bind_with (get_run s)
  rw [h.ready.user]
  rfl

variable [inst : Bindings]

private theorem Opcode.protected (op : Opcode i s esc c ip x n j keep) (h : FullReady s)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) =
        some (.error (if c.lock_prefix_present then Prefix.ud else gp0),afterFetches z j)) :
    FullReplay i s := by
  cases lock : c.lock_prefix_present with
  | true =>
    apply op.ud h
    intro z v
    rw [run z v,lock]
    rfl
  | false =>
    refine .fault h j ⟨GP_Exception,0,0⟩ (.inl rfl) ?_
    intro z v
    apply op.error v
    rw [run z v,lock]
    rfl

private theorem Opcode.interruptFlag (op : Opcode i s false c ip x n j keep)
    (h : FullReady s) (shadow : Bool)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder false ip c).run (afterFetches z n) =
        if c.lock_prefix_present then some (.error Prefix.ud,afterFetches z j)
        else some (.error gp0,denied (afterFetches z j) (BitVec.add ip 1#64) shadow)) :
    PathReplay i s := by
  cases lock : c.lock_prefix_present with
  | true =>
    apply FullReplay.path
    apply op.ud h
    intro z v
    rw [run z v,lock]
    rfl
  | false =>
    have exec (z : BusCpu) (v : Prefix.Variant i s z) :
        Fetch_And_Execute.run z =
          some (.error gp0,denied (afterFetches z j) (BitVec.add ip 1#64) shadow) := by
      apply op.error v
      rw [run z v,lock]
      rfl
    refine ⟨.error gp0,_,exec s (.self i s),denied_exit h _ _ _,?_⟩
    intro st m es eq _
    have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
    exact ⟨_,exec _ v,⟨rfl,rfl,rfl,rfl,fun _ same => same⟩,denied_exit (h.variant v) _ _ _⟩

omit [inst : Bindings] in
theorem FullReady.fetched (h : FullReady s) (n : Nat) : FullReady (afterFetches s n) := by
  have a := h.after n
  exact ⟨⟨h.ready.user,h.ready.flat,⟨h.ready.code.code,h.ready.code.data⟩,h.ready.csStack,
    h.ready.active,h.ready.stack,h.ready.descriptor,h.ready.concurrent,h.ready.uart,h.ready.stores⟩,
    a.user h.ready.user,a.segments,h.masked⟩

private theorem decode06 (s : BusCpu) (ip : Addr) (c : Instruction_Context)
    (m : In64BitMode s) (f : DecoderFeatures s) :
    (Decode_Legacy_1_Opcode_06 ip c).run s =
      (Instructions.CLTS (BitVec.add ip 1#64) c).run s := by
  unfold Decode_Legacy_1_Opcode_06
  decoder_select s m f [] (show Select_Legacy_1_Opcode_06 c true 0 = .ok 1 from rfl)
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

private theorem dispatch06 (op : Opcode i s true c ip 0x06 n j keep)
    (m : In64BitMode (afterFetches z j)) (v : Prefix.Variant i s z) :
    (decoder true ip c).run (afterFetches z n) =
      some ((Decode_Legacy_1_Opcode_06 ip c).run (afterFetches z j)) := by
  change (Decode_Legacy_1 ip c).run (afterFetches z n) = _
  unfold Decode_Legacy_1
  rw [ite_eq_right (fun a => Bool.false_ne_true (op.legacy.1.1.2.1.symm.trans a))]
  rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v)]
  rw [partialSpecM_liftTotal_bind_run _ _ m]
  rfl

private theorem decodeFA (s : BusCpu) (ip : Addr) (c : Instruction_Context)
    (m : In64BitMode s) (f : DecoderFeatures s) :
    (Decode_Legacy_0_Opcode_FA ip c).run s =
      (Instructions.CLI (BitVec.add ip 1#64) c).run s := by
  unfold Decode_Legacy_0_Opcode_FA
  decoder_select s m f [] (show Select_Legacy_0_Opcode_FA c true 0 = .ok 1 from rfl)
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

private theorem dispatchFA (op : Opcode i s false c ip 0xFA n j keep)
    (m : In64BitMode (afterFetches z j)) (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((Decode_Legacy_0_Opcode_FA ip c).run (afterFetches z j)) := by
  change (Decode_Legacy_0 ip c).run (afterFetches z n) = _
  unfold Decode_Legacy_0
  rw [ite_eq_right (fun a => Bool.false_ne_true (op.legacy.1.1.2.1.symm.trans a))]
  rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v)]
  rw [partialSpecM_liftTotal_bind_run _ _ m]
  rfl

private theorem decodeFB (s : BusCpu) (ip : Addr) (c : Instruction_Context)
    (m : In64BitMode s) (f : DecoderFeatures s) :
    (Decode_Legacy_0_Opcode_FB ip c).run s =
      (Instructions.STI (BitVec.add ip 1#64) c).run s := by
  unfold Decode_Legacy_0_Opcode_FB
  decoder_select s m f [] (show Select_Legacy_0_Opcode_FB c true 0 = .ok 1 from rfl)
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

private theorem dispatchFB (op : Opcode i s false c ip 0xFB n j keep)
    (m : In64BitMode (afterFetches z j)) (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((Decode_Legacy_0_Opcode_FB ip c).run (afterFetches z j)) := by
  change (Decode_Legacy_0 ip c).run (afterFetches z n) = _
  unfold Decode_Legacy_0
  rw [ite_eq_right (fun a => Bool.false_ne_true (op.legacy.1.1.2.1.symm.trans a))]
  rw [partialSpecM_liftTotal_bind_run _ _ (op.read z v)]
  rw [partialSpecM_liftTotal_bind_run _ _ m]
  rfl

theorem Opcode.hlt (op : Opcode i s false c ip 0xf4 n j keep)
    (h : FullReady s) (mode : Prefix.Mode s) (env : Walk.PlatformControls inst)
    (vm : s.VMX_Operation_Mode = .Outside_VMX_Operation) : FullReplay i s := by
  apply op.protected h
  intro z v
  have m := mode.after v j
  change (Decode_Legacy_0 ip c).run (afterFetches z n) = _
  rw [decodeLegacy0_run_of_opcodeF4 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m,
    decodeLegacy0OpcodeF4_run_of_hlt _ _ _ m (features env _)]
  cases lock : c.lock_prefix_present with
  | true => unfold Instructions.HLT; rw [lock]; rfl
  | false =>
    have ready := (h.variant v).fetched j
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact congrArg some (hlt_denied ready vm lock (BitVec.add ip 1#64))

theorem Opcode.clts (op : Opcode i s true c ip 0x06 n j keep)
    (h : FullReady s) (mode : Prefix.Mode s) (machine : Walk.Machine inst s) :
    FullReplay i s := by
  apply op.protected h
  intro z v
  have m := mode.after v j
  rw [dispatch06 op m v,decode06 _ _ _ m (features machine.env _)]
  cases lock : c.lock_prefix_present with
  | true => unfold Instructions.CLTS; rw [lock]; rfl
  | false =>
    obtain ⟨st,b,es,eq,rfl⟩ := v
    let t := afterFetches (perturb s st b es) j
    have md : Prefix.Mode t := ⟨mode.cs,mode.lma,mode.paging⟩
    have ready : FullReady t := (h.variant (i := i) (z := perturb s st b es) ⟨st,b,es,eq,rfl⟩).fetched j
    exact congrArg some (clts_denied ready md lock (BitVec.add ip 1#64))

theorem Opcode.cli (op : Opcode i s false c ip 0xFA n j keep)
    (h : FullReady s) (mode : Prefix.Mode s) (machine : Walk.Machine inst s) :
    PathReplay i s := by
  apply op.interruptFlag h false
  intro z v
  have m := mode.after v j
  rw [dispatchFA op m v,decodeFA _ _ _ m (features machine.env _)]
  cases lock : c.lock_prefix_present with
  | true => unfold Instructions.CLI; rw [lock]; rfl
  | false =>
    obtain ⟨st,b,es,eq,rfl⟩ := v
    let t := afterFetches (perturb s st b es) j
    have md : Prefix.Mode t := ⟨mode.cs,mode.lma,mode.paging⟩
    have ready : FullReady t := (h.variant (i := i) (z := perturb s st b es) ⟨st,b,es,eq,rfl⟩).fetched j
    have vir : Prelude.CR4.VirtualInterruptsDisabled t.CR4 := by
      change Prelude.CR4.VirtualInterruptsDisabled s.CR4
      rw [machine.cr4]
      exact ⟨rfl,rfl⟩
    exact congrArg some (cli_denied ready md vir lock (BitVec.add ip 1#64))

theorem Opcode.sti (op : Opcode i s false c ip 0xFB n j keep)
    (h : FullReady s) (mode : Prefix.Mode s) (machine : Walk.Machine inst s) :
    PathReplay i s := by
  apply op.interruptFlag h true
  intro z v
  have m := mode.after v j
  rw [dispatchFB op m v,decodeFB _ _ _ m (features machine.env _)]
  cases lock : c.lock_prefix_present with
  | true => unfold Instructions.STI; rw [lock]; rfl
  | false =>
    obtain ⟨st,b,es,eq,rfl⟩ := v
    let t := afterFetches (perturb s st b es) j
    have md : Prefix.Mode t := ⟨mode.cs,mode.lma,mode.paging⟩
    have ready : FullReady t := (h.variant (i := i) (z := perturb s st b es) ⟨st,b,es,eq,rfl⟩).fetched j
    have vir : Prelude.CR4.VirtualInterruptsDisabled t.CR4 := by
      change Prelude.CR4.VirtualInterruptsDisabled s.CR4
      rw [machine.cr4]
      exact ⟨rfl,rfl⟩
    exact congrArg some (sti_denied ready md vir lock (BitVec.add ip 1#64))

end Kernel.Proofs.Direct.UserInstr
