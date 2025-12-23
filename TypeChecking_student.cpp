#include "TypeChecking.h"

using namespace symbol;


namespace semantics
{

	const types::Type* TypeChecking::visit_student(const SimpleVar *v)
	{
		if ( !(env.getVarEnv()->contains(v->getName())) )
		{
			error( v, "undefined variable");
			//undeclared variables is treated as INT variable
			insertVar( v->getName(), SymTabEntry(env.getVarEnv()->getLevel(),
																new types::INT(),
																v) );
			return int_type;
		}
		else
		{
			const types::Type*	t = env.getVarEnv()->lookup(v->getName()).info->actual();

			if (dynamic_cast<const types::FUNCTION *>(t) != NULL )
			{
				error( v, "function with the same name exists");
				//undeclared variables is treated as INT variable
				return int_type;
			}
			return t;
		}
	}

/*	const types::Type* TypeChecking::visit_student(const FieldVar *v)
	{
		//add your implementation here
		//syntax: lvalue.fieldname
		
		Algorithm:
			1.	Perform type checking on lvalue, and get its data type (say t)
			2.	if t is not a record type
					report an error
					return INT
				else
			3.		cast t to RECORD *;
			4.		For each filed in the RECORD definition
						if the fieldname is the one we are looking for
							return the type of current field
			5.		report an error for non-existing field
			6.		return INT.
	}
*/
	const types::Type* TypeChecking::visit_student(const SubscriptVar *v)
	{
		//add your implementation here
		//syntax: lvalue[index_exp]
		/*
		Algorithm:
			1.	Perform type checking on lvalue, and get its data type (say t)
				Notes: In the rest of this project, when I say perform type checking on 
						an expression/construct e and get its data type, it means call visit 
						method and pass e as the argument and save its return value to t.
						types::Type * t;   //t is declared as a pointer to types::Type
						t = visit( e );
			2.	if t is not ARRAY type
					report an error
			3.	Perform type checking on index_exp, and get its data type (say te)
			4.	if te is not INT
					report an error
			5.	if t is not ARRAY
					return INT
				else
					return the type of array element which can be
					found at ((ARRAY *)t)
		*/
		const types::Type* t = visit( v->getVar() );
		if (dynamic_cast<const types::ARRAY *>(t->actual()) == NULL )
			{
				error(v, "not an ARRAY");
			}
		
		const types::Type* te = visit( v->getIndex() );
		if (dynamic_cast<const types::INT *>(te->actual()) == NULL )
			{
				error(v, "not an INT");
			}
		
		if (dynamic_cast<const types::ARRAY *>(t->actual()) == NULL )
			{
				return int_type;
			}
		else
			{
				const types::ARRAY* et = dynamic_cast<const types::ARRAY*>( t->actual() );
				return et->getElement();
			}
		//return void_type;   //statements added to avoid compile error. You may need to remove this statement
	}


	const types::Type* TypeChecking::visit_student(const OpExp *e)
	{
		//add your implementation here
		//syntax: left_exp Operightor right_exp
		/*
		Algorithm:
			1.	Perform type checking on left_exp, and get its data type (say lt)
			2.	Perform type checking on right_exp, and get its data type (say rt)
			3.	if Operightor is one of +, -, *, /
					if lt is not an INT, report an error
					if rt is not an INT, report an error
					return INT
			4.	else if Operightor is one of >, >=, <, <=
					if lt is not an INT/STRING, report an error
					if rt is not an INT/STRING, report an error
					if lt and rt are not compatible
						report an error
					return INT;
			5.	else //i.e. =, <> 
					if lt is not an INT/STRING/ARRAY/RECORD/NIL, report an error
					if rt is not an INT/STRING/ARRAY/RECORD/NIL, report an error
					if lt and rt are not compatible
						report an error
					if both lt and rt are NIL
						report an error
					return INT
		*/
		const types::Type* lt = visit( e->getLeft() );
		const types::Type* rt = visit( e->getRight() );
		const types::Type* left = lt->actual();
		const types::Type* right = rt->actual();

		OpExp::OpType op = e->getOper();

		if (op == OpExp::PLUS || op == OpExp::MINUS || op == OpExp::MUL  || op == OpExp::DIV)
		{
			if (dynamic_cast<const types::INT *>(lt) == NULL )
				{
					error(e, "not an INT");
				}
			if (dynamic_cast<const types::INT *>(rt) == NULL )
				{
					error(e, "not an INT");
				}
			return int_type;
		}
		else if (op == OpExp::LT || op == OpExp::LE || op == OpExp::GT || op == OpExp::GE)
		{
			{
				if ( dynamic_cast<const types::INT*>(left) == NULL && dynamic_cast<const types::STRING*>(left) == NULL )
				{
					error(e, "left expression is not string or int");
				}
				if ( dynamic_cast<const types::INT*>(right) == NULL && dynamic_cast<const types::STRING*>(right) == NULL )
				{
					error(e, "right expression is not string or int");
				}
				if ( dynamic_cast<const types::INT*>(left) != NULL && dynamic_cast<const types::STRING*>(right) != NULL )
				{
					error(e, "incompatible types for: >, >=, <, <=");
				}
				if ( dynamic_cast<const types::STRING*>(left) != NULL && dynamic_cast<const types::INT*>(right) != NULL )
				{
					error(e, "incompatible types for: >, >=, <, <=");
				}

				return int_type;
			}

		}

		else
		{
			if ( dynamic_cast<const types::INT*>(left)    == NULL &&
				dynamic_cast<const types::STRING*>(left) == NULL &&
				dynamic_cast<const types::ARRAY*>(left)  == NULL &&
				dynamic_cast<const types::RECORD*>(left) == NULL &&
				dynamic_cast<const types::NIL*>(left)    == NULL )
			{
				error(e, "left expression is not a: INT/STRING/ARRAY/RECORD/NIL");
			}

			// rt must be INT/STRING/ARRAY/RECORD/NIL
			if ( dynamic_cast<const types::INT*>(right)    == NULL &&
				dynamic_cast<const types::STRING*>(right) == NULL &&
				dynamic_cast<const types::ARRAY*>(right)  == NULL &&
				dynamic_cast<const types::RECORD*>(right) == NULL &&
				dynamic_cast<const types::NIL*>(right)    == NULL )
			{
				error(e, "right expression is not a: INT/STRING/ARRAY/RECORD/NIL");
			}

			if ( !( lt->coerceTo(rt) && rt->coerceTo(lt) ) )
			{
				error(e, "incompatible types for: =, <> ");
			}

			if ( dynamic_cast<const types::NIL*>(left) != NULL &&
				dynamic_cast<const types::NIL*>(right) != NULL )
			{
				error(e, "NIL expressions");
			}

			return int_type;
		}
		//return void_type;   //statements added to avoid compile error. You may need to remove this statement
	}

	const types::Type* TypeChecking::visit_student(const VarExp *e)
	{
		const types::Type*		t = visit( e->getVar() );
		return t->actual();
	}

	const types::Type* TypeChecking::visit_student(const NilExp *e)
	{
		return nil_type;
	}

	const types::Type* TypeChecking::visit_student(const IntExp *e)
	{
		return int_type;
	}

	const types::Type* TypeChecking::visit_student(const StringExp *e)
	{
		return str_type;
	}

	const types::Type* TypeChecking::visit_student(const CallExp *e)
	{
		//add your implementation here
		//syntax: fname(exp1, exp2, ..., expn)
		/*
		Algorithm:
			things that can go wrong:
				1. fname is undefined
				2. fname is defined as variable
				3. the type of exp_i doesn't match the type of param_i
				4. the # of expressions doesn't match the # of parameters

			1.	check if fname is defined by looking up the symbol table
			2.	if fname is not defined, report an error, and return INT
			3.	if fname is defined, get its data type, say t
			4.	if t is not FUNCTION, report an error and return INT;
				convert t to FUNCTION *.
			5.	Let c_arg refers to the first argument (argument list can be found in CallExp)
				Let c_par refers to the first parameter (parameter list can be found in FUNCTION)
			6.	repeat as long as both c_arg and c_par are not NULL
					perform type checking on c_arg and get its type, see ta
					if ( ta is not compatible with type of c_par )
						report an error
					update c_arg to refer to next argument
					update c_par to refer to next parameter
				end repeat
			7.	if (c_arg is not null && c_par is null )
					report an error: too many arguments provided
			8.	if (c_arg is null && c_par is not null )
					report an error: too few arguments provided
			9.	return the result type of the function (can be found in t)
		*/
		if (!(env.getVarEnv()->contains(e->getFunc())))
	{
		error(e, "undefined function");
		return int_type;
	}

	const types::Type* t = env.getVarEnv()->lookup(e->getFunc()).info->actual();

	if (dynamic_cast<const types::FUNCTION*>(t) == NULL)
	{
		error(e, "name is not a function");
		return int_type;
	}

	const types::FUNCTION* func =
		(const types::FUNCTION*) t;

	const ExpList* c_arg = e->getArgs();
	vector<const types::Type*> paramTypes = func->getFieldType();
	int c_par = 0;

	while (c_arg != NULL && c_par < (int)paramTypes.size())
	{
		const types::Type* ta = visit(c_arg->getHead());
		const types::Type* pt = paramTypes[c_par];

		if (!ta->coerceTo(pt))
		{
			error(e, "argument and parameter types don't match");
		}

		c_arg = c_arg->getRest();
		c_par++;
	}

	if (c_arg != NULL && c_par >= (int)paramTypes.size())
	{
		error(e, "too many arguments");
	}

	if (c_arg == NULL && c_par < (int)paramTypes.size())
	{
		error(e, "too few arguments");
	}

	return func->getResult();
	
	//return void_type;   //statements added to avoid compile error. You may need to remove this statement
}

/*	const types::Type* TypeChecking::visit_student(const RecordExp *e)
	{
		//add your implementation here
		//syntax: record_type {f1=exp1, ..., fn=expn}
	}
*/

	const types::Type* TypeChecking::visit_student(const SeqExp *e)
	{
		//add your implementation here
		//syntax: exp1; exp2; exp3; ....; expn
		/*
		Algorithm:
			declare t as types::Type* and initialized it as VOID
			for each expression exp_i in the list
				perform type checking on exp_i and save its data type to t
			return t;
		*/
		const types::Type* t = void_type;
		const ExpList* list = e->getList();
		while (list != NULL)
		{
			t = visit(list->getHead());
			list = list->getRest();
		}
		
		return t;
	}

	const types::Type* TypeChecking::visit_student(const AssignExp *e)
	{
		//add your implementation here
		//syntax: lvalue := exp
		/*
		Algorithm:
			1.	perform type checking on lvalue and save its data type to t
			2.	perform type checking on exp and save its data type to te
			3.	if ( te is NOT compatible with t )
					report an error
			4.	return VOID
		*/
		const types::Type* t  = visit(e->getVar());
		const types::Type* te = visit(e->getExp());

		if (!te->coerceTo(t))
		{
			error(e, "incompatible assignment types");
		}
		return void_type;   //statements added to avoid compile error. You may need to remove this statement
	}

	const types::Type* TypeChecking::visit_student(const IfExp *e)
	{
		//add your implementation here
		//syntax: if test then
		//				exp1
		//			else
		//				exp2

		/*
		Algorithm:
			1.	perform type checking on test and save its data type to t
			2.	if t is not INT, report an error
			3.	perform type checking on exp1 and save its data type to t1
			4.	if it is a if-then satement (no else-clause)
					if t1 is not VOID, report an error
					return VOID;
			5.	else (if-then-else expression)
					perform type checking on exp2 and save its data type to t2
					if t1 is compatible with t2
						return t2
					else if t2 is compatible with t1
						return t1
					else
						report an error;
						return t1
		*/
		const types::Type* t = visit(e->getTest());
		if (dynamic_cast<const types::INT*>(t->actual()) == NULL)
		{
			error(e, "test is not int");
		}

		const types::Type* t1 = visit(e->getThenClause());
		if (e->getElseClause() == NULL)
		{
			if (dynamic_cast<const types::VOID*>(t1->actual()) == NULL)
			{
				error(e, "if-then is not void");
			}
			return void_type;
		}
		else
		{
			const types::Type* t2 = visit(e->getElseClause());
			if (t1->coerceTo(t2))
			{
				return t2;
			}
			else if (t2->coerceTo(t1))
			{
				return t1;
			}
			else
			{
				error(e, "incompatible types: if-then-else");
				return t1;
			}
		}
		//return void_type;   //statements added to avoid compile error. You may need to remove this statement
	}

	const types::Type* TypeChecking::visit_student(const WhileExp *e)
	{
		//add your implementation here
		//syntax: while test do exp1
		/*
		Algorithm:
			1.	perform type checking on test and save its data type to t
			2.	if t is not INT, report an error
			3.	perform type checking on exp1 and save its data type to t1
			4.	if t1 is not VOID, report an error
			5.	return VOID;
		*/
		const types::Type* t = visit(e->getTest());
		if (dynamic_cast<const types::INT*>(t->actual()) == NULL)
		{
			error(e, "while test expression is not an int");
		}

		const types::Type* t1 = visit(e->getBody());
		if (dynamic_cast<const types::VOID*>(t1->actual()) == NULL)
		{
			error(e, "while body is not void");
		}
		return void_type;   //statements added to avoid compile error. You may need to remove this statement
	}

	const types::Type* TypeChecking::visit_student(const ForExp *e)
	{
		//add your implementation here
		//syntax: for vname := exp1 to exp2 do exp3
		/*
		Algorithm:
			1.	Create a new scope for var/function symbol table
			2.	Perform type checking on (vname := exp1), which is treated 
				as a variable declarightion
			3.	lookup var/function symbol table to find and save the data type of vname
				to t1;
			4.	if t1 is not INT, report an error
			5.	Perform type checking on exp2, and save its data type to t2
			6.	if t2 is not INT, report an error
			7.	Perform type checking on exp3, and save its data type to t3
			8.	if t3 is not VOID, report an error
			9.	end the scope of var/function symbol table
			10.	return VOID;
		*/
		env.getVarEnv()->beginScope();
		visit(e->getVar());
		const types::Type* t1 = env.getVarEnv()->lookup(e->getVar()->getName()).info->actual();
		if (dynamic_cast<const types::INT*>(t1->actual()) == NULL)
		{
			error(e, "for loop expression (1) is not int");
		}

		const types::Type* t2 = visit(e->getHi());
		if (dynamic_cast<const types::INT*>(t2->actual()) == NULL)
		{
			error(e, "for loop expression (2) is not int");
		}

		const types::Type* t3 = visit(e->getBody());
		if (dynamic_cast<const types::VOID*>(t3->actual()) == NULL)
		{
			error(e, "for loop body must be void");
		}
		env.getVarEnv()->endScope();

		return void_type;   //statements added to avoid compile error. You may need to remove this statement
	}

	const types::Type* TypeChecking::visit_student(const BreakExp *e)
	{
		//add your implementation here
		/*Algorithm:
			return VOID if  you don't want bonus points.
		*/
		return void_type;   //statements added to avoid compile error. You may need to remove this statement
	}

	const types::Type* TypeChecking::visit_student(const LetExp *e)
	{
		//add your implementation here
		//syntax: let decls in exps end
		/*
		Algorithm:
			1.	Create a new scope for var/function symbol table
			2.	Create a new scope for type symbol table
			3.	for each decl in the declarightion list
					perform type checking on the decl
			4.	Perform type checking on the exp and save its data type to t
			5.	end scope of both symbol tables
			6.	return t;

		*/
		env.getVarEnv()->beginScope();
		env.getTypeEnv()->beginScope();

		const DecList* decl = e->getDecs();
		while (decl != NULL)
		{
			const Dec* d = decl->getHead();
			visit(d);
			decl = decl->getRest();
		}

		const types::Type* t = visit(e->getBody());

		env.getTypeEnv()->endScope();
		env.getVarEnv()->endScope();
		return t;
	}

	const types::Type* TypeChecking::visit_student(const ArrayExp *e)
	{
		//add your implementation here
		//syntax: array_type [exp1] of exp2
		/*
		Algorithm:
			1.	if array_type doesn't exists in the type symbol table. 
					report an error;
					Let t be ARRAY of INT
			2.	else
					lookup type symbol table to find and save its type
					to t;
					if t is not ARRAY, 
						report an error;
						Let t be ARRAY of INT
			3.	perform type checking on exp1 and save its type to t1
			4.	if t1 is not INT, report an error
			5.	perform type checking on exp2 and save its type to t2
			6.	if t2 is not compatible to ((ARRAY *)t)->getElement();
					report an error
			7.	return t;
		*/
		const types::Type* t;
		string a_name = e->getType();

		if (!(env.getTypeEnv()->contains(a_name)))
		{
			error(e, "undefined type" + a_name);
			t = new types::ARRAY(new types::INT());
		}
		else
		{
			t = env.getTypeEnv()->lookup(a_name).info;
			if (dynamic_cast<const types::ARRAY*>(t->actual()) == NULL)
			{
				error(e, "must be array type");
				t = new types::ARRAY(new types::INT());
			}
		}

		const types::Type* t1 = visit(e->getSize());
		if (dynamic_cast<const types::INT*>(t1->actual()) == NULL)
		{
			error(e, "array size is not int");
		}

		const types::Type* t2 = visit(e->getInit());
		const types::ARRAY* at = dynamic_cast<const types::ARRAY*>(t->actual());
		if (at != NULL)
		{
			const types::Type* elem = at->getElement();
			if (!t2->coerceTo(elem))
			{
				error(e, "type mismatch: does not match element type");
			}
		}

		return t;
		//return void_type;   //statements added to avoid compile error. You may need to remove this statement
	}

/*	const types::Type* TypeChecking::visit_student(const FunctionDec *d)
	{
		//add your implementation 
		//syntax: function fname(p1:type1, ..., pn:typen) : rtype = exp1
	}
*/

	const types::Type* TypeChecking::visit_student(const VarDec *d)
	{
		//add your implementation here
		// syntax: var vname : Type = exp1
		/*
		Algorithm:
			1.	if vname is defined locally  (use localContains function)
					report an error
			2.	if Type is provided
					Let tt be INT
					if Type doesn't exist in type symbol table
						report an error
					else
						lookup type symbol table to find and save 
						its type information to tt;
					Perform type checking on exp1 and save its type to t1
					if t1 is not compatible with tt
						report an error
					insert vname into the var/function symbol table
			3.	else (Type is not provided)
					Perform type checking on exp1 and save its type to t1
					insert vname into the var/function symbol table
			4.	return NULL;
		*/
			if (env.getVarEnv()->localContains(d->getName()))
			{
				error(d, "variable redefined locally");
				return NULL;
			}

			if (d->getType() != NULL)
			{
				const types::Type* tt = int_type;

				string typeName = d->getType()->getName();
				if (!(env.getTypeEnv()->contains(typeName)))
				{
					error(d, "undefined type " + typeName);
				}
				else
				{
					tt = env.getTypeEnv()->lookup(typeName).info;
				}

				const types::Type* t1 = visit(d->getInit());
				if (!t1->coerceTo(tt))
				{
					error(d, "Type and expresion types are incompatibl");
				}

				insertVar(d->getName(),
						SymTabEntry(env.getVarEnv()->getLevel(),
									(types::Type*)tt->actual(),
									d));
			}
			else
			{
				const types::Type* t1 = visit(d->getInit());

				insertVar(d->getName(),
						SymTabEntry(env.getVarEnv()->getLevel(),
									(types::Type*)t1->actual(),
									d));
			}

			return NULL;

		//return void_type;   //statements added to avoid compile error. You may need to remove this statement
	}

	const types::Type* TypeChecking::visit_student(const TypeDec *d)
	{
		const types::Type*		type;
		types::NAME*			name = new types::NAME( d->getName() );
	
		//find type redefine in the consecutive type declarightions 
		const absyn::TypeDec*	td = d->getNext();
		while ( td != NULL ) {
			if ( td->getName() == d->getName() )
				error( td, "type redefined" );
			td = td->getNext();
		}

		name->bind( new types::INT() );	//just for avoiding the self loop, lefter it
							//will be replaced by actual value
		
		insertType(d->getName(), SymTabEntry(env.getVarEnv()->getLevel(), name, d));	

		if ( d->getNext() != NULL )
			visit( d->getNext() );
		type = visit( d->getTy() );

		name->bind( (types::Type *)type );
		env.getTypeEnv()->lookup(d->getName()) = SymTabEntry(env.getVarEnv()->getLevel(),
																name,
																d);	

		if ( name->isLoop() ) {
			error( d, "illegal cycle found in type definition" );
			name->bind( new types::INT() );
		}
		return NULL;

	}


	const types::Type* TypeChecking::visit_student(const NameTy *t)
	{
		if ( !(env.getTypeEnv()->contains(t->getName())) )
		{
			error(t, "undefined type name");
			return new types::INT();
		}

		return env.getTypeEnv()->lookup(t->getName()).info;
	}

/*	const types::Type* TypeChecking::visit_student(const RecordTy *t)
	{
		const absyn::Fieldeclist*		fl = t->getFields();

		if ( fl == NULL ) {
			//empty record
			return new types::RECORD( "", NULL, NULL );
		}
		else {
			types::RECORD		*r = NULL, *tail = NULL, *head = NULL;
	
			while ( fl != NULL ) {
				if ( !env.getTypeEnv()->contains(fl->getType()) )
					r = new types::RECORD(	fl->getName(),
											new types::INT(),
											NULL );
				else
					r = new types::RECORD(	fl->getName(),
											env.getTypeEnv()->lookup(fl->getType()).info,
											NULL );
				if ( head == NULL )
					head = tail = r;
				else {
					tail->setRest(r);
					tail = r;	
				}
				fl = fl->getRest();
			}
			return head;
		}	
	}
*/
	const types::Type* TypeChecking::visit_student(const ArrayTy *t)
	{
		if ( !(env.getTypeEnv()->contains(t->getName())) )
		{
			error(t, "undefined type");
			return new types::INT();
		}

		return new types::ARRAY( env.getTypeEnv()->lookup(t->getName()).info );
	}


	
} // end of namespace semantics



/*
Algorithm for extra features that are not required in the project
1. Break expression not in a loop
	algorithm:
	1. create a symbol table say lv (lv is actually a member data of class TypeChecking;
	2. everytime entering a loop:
			create a new scope for lv,
			insert breakSign into lv, its data type is INT
	3. everytime exiting a loop;
			destroy the scope for lv
	4. everytime entering a function declarightion
			create a new scope for lv,
			insert breakSign into lv, its data type is VOID
	5. everytime exiting a function;
			destroy the scope for lv
	6. in visit(BreakExp)
			lookup lv symbol table to find the definition of breakSign
			and get its data type t

			if t is VOID, report an error

2. No modification to loop variable
	algorithm:
	1. Everytime entering a for loop
			create a new scope for lv
			insert the loop variable into lv
	2. Every time leaving a for loop
			destroy the scope for lv
	3. In visit(AssignExp)
			if Var in the assignment expression is a simple var
				retrieve information (say v1) of var from the var/function symbol table
				retrieve information (say v2) of var from the lv symbol table
				if v1 and v2 points to the same node in the AbstractSyntaxTree,
					report an error

*/
