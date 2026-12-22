import Harness.Proofs.ProcessTransportHighSysMoveSpec
import Harness.Proofs.HighMainCertSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure Code Code.Port
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t a b c d : Slot.CPU} {p : Code.Port} {bs : Bytes}

private theorem liveOf (fixed : Keep s t p.modified)
    (status : p = .requestData → gpr t 13 = 1)
    (desc : gpr t 7 = p.fd) (r : p.ready s) : Code.Port.Live p s t := by
  refine ⟨fixed,status,?_,?_,?_⟩
  · cases p
    · exact congrArg (· + (-46#64)) (fixed 5 (by decide))
    · exact fixed 15 (by decide)
    · exact congrArg (· + (-46#64)) (fixed 5 (by decide))
    · exact fixed 8 (by decide)
    · exact congrArg (· + (-8#64)) (fixed 5 (by decide))
  · cases p
    · rfl
    · exact fixed.dword 12 (by decide)
    · rfl
    · exact fixed.dword 9 (by decide)
    · rfl
  · cases p
    · trivial
    · exact (fixed.dword 14 (by decide)).trans r
    · trivial
    · exact (fixed.dword 14 (by decide)).trans r
    · exact desc

private def afterEnter (b : Slot.CPU) : Code.Port → Reg → Word
  | .requestData => setReg (gpr b) 13 1
  | _ => gpr b

private theorem transferRegisters (h : Code.Port.Args p s a) (saved : Keep a b [0,1,11])
    (e : gpr c = afterEnter b p)
    (g : gpr d = gpr c) :
    Keep s d p.modified ∧ (p = .requestData → gpr d 13 = 1) ∧
    gpr d 7 = p.fd ∧ gpr d 0 = gpr b 0 ∧ gpr d 2 = BitVec.ofNat 64 (p.want s) ∧
    p.used d = p.used s := by
  have keep : Keep s b [0,1,2,6,7,11] := by
    intro r valid
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at valid
    obtain ⟨h0,h1,h2,h6,h7,h11⟩ := valid
    exact (saved _ (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨h0,h1,h11⟩)).trans (h.kept _ h0 h2 h6 h7)
  have indexEq : gpr b p.index = gpr s p.index := keep _ (by cases p <;> decide)
  have desc := (saved 7 (by decide)).trans h.descriptor
  have cnt := (saved 2 (by decide)).trans h.count
  rw [g,e]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i ne
    have eq : gpr b i = gpr s i := by
      apply keep
      intro mem
      apply ne
      cases p <;> simp only [modified,List.mem_cons,List.not_mem_nil,or_false] at * <;> grind
    rw [g,e]
    cases p <;> try exact eq
    change setReg (gpr b) 13 1 i = _
    have out : i ≠ 13 := by intro hi; subst i; exact ne (by decide)
    rw [setReg,ite_eq_right out,eq]
  · intro eq; subst p; rfl
  · cases p <;> exact desc
  · cases p <;> rfl
  · cases p <;> exact cnt
  · unfold Code.Port.used dword
    rw [g,e,←indexEq]
    cases p <;> rfl

private theorem pushed (h : Code.Port.Live p s d)
    (desc : gpr d 7 = p.fd) (rd : p.ready s)
    (g : gpr t = setReg (gpr d) p.index ((p.total d).setWidth 64)) :
    Code.Port.Live p s t ∧ p.used t = (p.total d).toNat ∧ gpr t 0 = gpr d 0 := by
  refine ⟨liveOf ?_ ?_ ?_ rd,?_,?_⟩
  · intro i ne
    rw [g,setReg,ite_eq_right]
    · exact h.fixed _ ne
    · intro eq; subst i; exact ne (by cases p <;> decide)
  · intro eq; subst p; rw [g]; exact h.status rfl
  · rw [g]; cases p <;> exact desc
  · rw [Code.Port.used,dword,g,setReg,ite_eq_left rfl,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
    have := (p.total d).isLt
    omega
  · rw [g]; cases p <;> rfl

private theorem account (h : Code.Port.Args p s a) (v : gpr d 0 = gpr b 0)
    (cnt : gpr d 2 = BitVec.ofNat 64 (p.want s))
    (sz : bs.length = copied a (gpr b 0)) (usedEq : p.used d = p.used s)
    (lt : p.used s < (p.limit s).toNat) :
    bs.length ≤ p.want s ∧
    guarded d p.abort p.add = (if bs.length = 0 then p.abort else p.add) ∧
    (bs.length ≠ 0 → (p.total d).toNat = p.used s + bs.length) := by
  have cap : p.want s ≤ 4096 := Nat.min_le_right _ _
  have rem : p.want s ≤ (p.limit s).toNat - p.used s := Nat.min_le_left _ _
  have low : (BitVec.ofNat 64 (p.want s)).toNat = p.want s := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have signed : (gpr d 2).toInt = ↑(p.want s) := by
    rw [cnt,BitVec.toInt_eq_toNat_cond,low,ite_eq_left (by omega)]
  rw [copied,h.count,low] at sz
  rw [guarded,v,signed]
  by_cases ret : (gpr b 0).toInt ≤ 0
  · rw [ite_eq_right (by omega)] at sz
    rw [ite_eq_left ret,sz,ite_eq_left rfl]
    exact ⟨Nat.zero_le _,rfl,fun bad => (bad rfl).elim⟩
  rw [ite_eq_right ret]
  by_cases small : (gpr b 0).toInt ≤ ↑(p.want s)
  · rw [ite_eq_left (by omega)] at sz
    have pos : bs.length ≠ 0 := by omega
    rw [decide_eq_true small,ite_eq_right pos]
    refine ⟨by omega,rfl,fun _ => ?_⟩
    have bound : bs.length ≤ p.want s := by omega
    have sign : (gpr b 0).msb = false := by
      rw [BitVec.msb_eq_toInt,decide_eq_false (by omega)]
    rw [BitVec.toNat_toInt_of_msb _ sign] at sz
    have lim := (p.limit s).isLt
    have lo : (dword d 0).toNat = bs.length := by
      rw [dword,v,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega),sz]
    rw [total,BitVec.toNat_add,lo,←Code.Port.used,usedEq,Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right (by omega)] at sz
    rw [decide_eq_false small,sz,ite_eq_left rfl]
    exact ⟨Nat.zero_le _,rfl,fun bad => (bad rfl).elim⟩

theorem stepWith (P : Slot.CPU → Slot.CPU → Nat → Prop)
    (project : ∀ {s t i}, P s t i → CertPath s t i)
    (join : ∀ {s t u i j}, P s t i → P t u j → P s u j)
    (entry : ∀ {s : Slot.CPU} (p : Code.Port), At s (p.site + 2) →
      ∃ t, P s t p.check ∧
        gpr t = match p with
          | .requestData => setReg (gpr s) 13 1
          | _ => gpr s)
    (testReturn : ∀ {p : Code.Port} {s : Slot.CPU}, At s p.check →
      ∃ t, P s t (Code.guarded s p.abort p.add) ∧ gpr t = gpr s)
    (advance : ∀ {p : Code.Port} {s : Slot.CPU}, At s p.add →
      ∃ t, P s t (if (p.total s).toNat < (p.limit s).toNat then p.top else p.done) ∧
        gpr t = setReg (gpr s) p.index ((p.total s).setWidth 64)) :
    ∀ {env : Secure.Environment Slot.Mem} {p : Code.Port} {s a b : Slot.CPU} {bs : Bytes},
      Http.Cpu.Path s a p.site → Code.Port.Args p s a → p.ready s →
      p.used s < (p.limit s).toNat → Code.Port.Trap env a b bs →
        ∃ t, P b t (p.next s bs.length) ∧ Code.Port.Result env p s a b t bs := by
  intro env p s a b bs path arg reg lt trap
  have resume : At b (p.site+2) := by
    refine ⟨trap.map,trap.resume.ready,path.wide,?_⟩
    rw [trap.resume.rip,path.ip]
    cases p <;> rfl
  obtain ⟨c,pre,e⟩ := entry p resume
  have ec : gpr c = afterEnter b p := by rw [e]; cases p <;> rfl
  obtain ⟨d,test,g⟩ := testReturn (p := p) (project pre).toAt
  obtain ⟨fixed,status,desc,v,cnt,ix⟩ := transferRegisters arg trap.resume.saved ec g
  have live := liveOf fixed status desc reg
  obtain ⟨bound,dst,success⟩ := account arg v cnt trap.size ix lt
  have result : ∀ {t : Slot.CPU}, P b t (p.next s bs.length) →
      Code.Port.Live p s t → gpr t 0 = gpr b 0 → p.used t = p.used s + bs.length →
      P b t (p.next s bs.length) ∧ Code.Port.Result env p s a b t bs := by
    intro t cert kept val n
    have post := project cert
    have act := Mixed.syscall path.ip path.ready path.mapped p.pin trap.step
    refine ⟨cert,kept,post.toAt,(Mixed.prepend path.walk act).append post.walk.forget,val,n,bound,?_,?_,?_⟩
    · have delta := trap.resume.change
      rw [arg.address,arg.syscall,←trap.size] at delta
      exact (Binary.Change.still path.mem).then (delta.then (.still post.mem))
    · intro read
      have data := trap.resume.supplied (arg.syscall.trans read)
      rw [arg.address,←trap.size,List.take_length] at data
      rw [post.mem]; exact data
    · intro write
      have data := trap.sent (arg.syscall.trans write)
      rw [arg.address,path.mem] at data
      exact data
  rw [guarded,g] at dst
  rw [guarded,dst] at test
  by_cases hit : bs.length = 0
  · rw [ite_eq_left hit] at test
    refine ⟨d,result ?_ live v (by rw [hit,Nat.add_zero,ix])⟩
    rw [Code.Port.next,ite_eq_left hit]
    exact join pre test
  rw [ite_eq_right hit] at test
  obtain ⟨t,add,put⟩ := advance (p := p) (project test).toAt
  obtain ⟨kept,used',val⟩ := pushed live desc reg put
  refine ⟨t,result ?_ kept (val.trans v) (used'.trans (success hit))⟩
  rw [Code.Port.next,ite_eq_right hit]
  rw [success hit,live.limit] at add
  exact join (join pre test) add

theorem step (entry : HighMain.Enter) (testReturn : HighMain.Guard)
    (advance : HighMain.Count) : Step := by
  exact stepWith CertPath (fun h => h) (fun a b => a.join b) entry testReturn advance

theorem move (issue : ToSyscall) (finish : Step) : Move := by
  intro p s here ready lt
  obtain ⟨a,path,args⟩ := issue here ready lt
  refine ⟨a,path,args,?_⟩
  intro env b bs trap
  exact finish path.forget args ready lt trap

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
