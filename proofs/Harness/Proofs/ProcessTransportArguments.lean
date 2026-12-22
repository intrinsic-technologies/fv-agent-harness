import Harness.Proofs.ProcessTransportLocals

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

def twice (x : Word) := x + (x <<< 0)

structure SavedArguments (s t : X86.State σ) (bp : Word) : Prop where
  next : At t 0x45c
  path : CertWalk s t
  delta : Binary.Change s t (bp.toNat-80) (bp.toNat-40)
  kept : Keep s t [0,13]
  flags : gpr t 13 = (dword s 6).setWidth 64
  seq : memLoad t.external (localAt bp 52) 32 = dword s 7
  payload : memLoad t.external (localAt bp 72) 64 = gpr s 2
  opt : memLoad t.external (localAt bp 64) 64 = twice (gpr s 3)
  header : memLoad t.external (localAt bp 80) 64 = twice (gpr s 3) + 20
  len : memLoad t.external (localAt bp 48) 64 = gpr s 1

theorem saveArguments [Separate σ] (p : At s 0x43d) {bp : Word} (ptr : gpr s 5 = bp)
    (space : Locals s bp) : ∃ t, SavedArguments s t bp := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op43d p.wide) 0x440 13 ((dword s 6).setWidth 64)
    (pinned43d p.wide) p.ip rfl rfl
  have ha := space.move (Binary.Change.still (lo := 0) (hi := 0) pa.mem)
  have ba : gpr a 5 = bp := by rw [ga]; exact ptr
  obtain ⟨b,sb⟩ := ha.spill (op := op440 p.wide) pa.toAt 0x443 52 (dword a 7)
    (pinned440 p.wide) (fun w => ⟨pa.ip,by rw [← ba] at w; exact w⟩)
    rfl (by rw [← ba]; rfl)
  have bb : gpr b 5 = bp := by rw [sb.store.regs]; exact ba
  obtain ⟨c,sc⟩ := sb.space.spill (op := op443 p.wide) sb.atNext 0x447 72 (gpr b 2)
    (pinned443 p.wide) (fun w => ⟨sb.atNext.ip,by rw [← bb] at w; exact w⟩)
    rfl (by rw [← bb]; rfl)
  obtain ⟨d,pd,gd⟩ := (CertPath.start sc.atNext).edit (op := op447 p.wide) 0x44b 0
    (twice (gpr c 3) + 0) (pinned447 p.wide) sc.atNext.ip rfl rfl
  have hd := sc.space.move (Binary.Change.still (lo := 0) (hi := 0) pd.mem)
  have bd : gpr d 5 = bp := by rw [gd,sc.store.regs]; exact bb
  obtain ⟨e,se⟩ := hd.spill (op := op44b p.wide) pd.toAt 0x44f 64 (gpr d 0)
    (pinned44b p.wide) (fun w => ⟨pd.ip,by rw [← bd] at w; exact w⟩)
    rfl (by rw [← bd]; rfl)
  obtain ⟨f,pf,gf⟩ := (CertPath.start se.atNext).edit (op := op44f p.wide) 0x454 0
    (twice (gpr e 3) + 20) (pinned44f p.wide) se.atNext.ip rfl rfl
  have hf := se.space.move (Binary.Change.still (lo := 0) (hi := 0) pf.mem)
  have bf : gpr f 5 = bp := by rw [gf,se.store.regs]; exact bd
  obtain ⟨g,sg⟩ := hf.spill (op := op454 p.wide) pf.toAt 0x458 80 (gpr f 0)
    (pinned454 p.wide) (fun w => ⟨pf.ip,by rw [← bf] at w; exact w⟩)
    rfl (by rw [← bf]; rfl)
  have bg : gpr g 5 = bp := by rw [sg.store.regs]; exact bf
  obtain ⟨t,st⟩ := sg.space.spill (op := op458 p.wide) sg.atNext 0x45c 48 (gpr g 1)
    (pinned458 p.wide) (fun w => ⟨sg.atNext.ip,by rw [← bg] at w; exact w⟩)
    rfl (by rw [← bg]; rfl)
  have path := ((((((pa.walk.join (CertWalk.one sb.store.cert)).join (CertWalk.one sc.store.cert)).join
    pd.walk).join (CertWalk.one se.store.cert)).join pf.walk).join (CertWalk.one sg.store.cert)).join
    (CertWalk.one st.store.cert)
  have ch := (((((((Binary.Change.still pa.mem).then sb.delta).then sc.delta).then
    (.still pd.mem)).then se.delta).then (.still pf.mem)).then sg.delta).then st.delta
  refine ⟨t,st.atNext,path,ch,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [st.store.regs,sg.store.regs,gf,se.store.regs,gd,sc.store.regs,sb.store.regs,ga]
    simp only [setReg,free.1,free.2,ite_false]
  · rw [st.store.regs,sg.store.regs,gf,se.store.regs,gd,sc.store.regs,sb.store.regs,ga]; rfl
  · rw [st.other 52 32,sg.other 52 32,pf.mem,se.other 52 32,pd.mem,sc.other 52 32,sb.value]
    unfold dword
    rw [ga]; rfl
  · rw [st.other 72 64,sg.other 72 64,pf.mem,se.other 72 64,pd.mem,sc.value,sb.store.regs,ga]; rfl
  · rw [st.other 64 64,sg.other 64 64,pf.mem,se.value,gd,show twice (gpr c 3) + 0 = twice (gpr c 3) by simp,
      sc.store.regs,sb.store.regs,ga]; rfl
  · rw [st.other 80 64,sg.value,gf,se.store.regs,gd,sc.store.regs,sb.store.regs,ga]; rfl
  · rw [st.value,sg.store.regs,gf,se.store.regs,gd,sc.store.regs,sb.store.regs,ga]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport
